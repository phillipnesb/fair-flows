"""Covenant Messenger: end-to-end encrypted messages over the Covenant Relay, with signed copy
grants and the "Kind Delivery" rules.

Security uses only standard, widely reviewed primitives from the `cryptography` package:
Ed25519 signatures, X25519 key agreement, HKDF-SHA256 and ChaCha20-Poly1305. No new cryptography
is invented here; what is new is *what gets signed* (every copy grant) so that any observer can
check the relay rules proved in the Lean library (System.grant_keeps_one, grant_le_half_gap,
Relay.copies_conserved). This code has not had an independent security review.

Kind Delivery (the "empathetic" rules; each is enforced in code and tested):
  1. Honest status: a message is shown as DELIVERED only after the recipient's signed
     acknowledgement verifies. Otherwise it is QUEUED, CARRIED or EXPIRED, never a guess.
  2. Honest estimates: delivery estimates come from the recorded relay simulation and are
     labelled as a model; outside the simulated range the answer is "unknown".
  3. Quiet hours: non-urgent messages wait silently during the recipient's quiet hours.
  4. Urgency is a budget: each sender has a small number of urgent tokens per recipient, so
     "urgent" cannot be used to override quiet hours without limit. Tokens are conserved.
  5. Consent: read receipts are sent only if the recipient has turned them on.
"""
import hashlib, json, os
from cryptography.exceptions import InvalidSignature, InvalidTag
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

L_MAX = 8                       # copy budget per message (Relay simulation value)
RAW = (serialization.Encoding.Raw, serialization.PublicFormat.Raw)


def canon(obj):
    """Canonical bytes of a frame without its signature: what is signed and hashed."""
    return json.dumps({k: v for k, v in obj.items() if k != 'sig'}, sort_keys=True,
                      separators=(',', ':')).encode()


def half_gap(x, y):
    return (x - y) // 2 if y + 2 <= x else 0


def grant_amount(x, y):
    """The proved hand-over rule (floor 1): min(x - 1, half_gap(x, y))."""
    return min(max(x - 1, 0), half_gap(x, y))


def verify_sig(pub_hex, data, sig_hex):
    try:
        Ed25519PublicKey.from_public_bytes(bytes.fromhex(pub_hex)).verify(bytes.fromhex(sig_hex), data)
        return True
    except (InvalidSignature, ValueError):
        return False


class Identity:
    def __init__(self, seed=None):
        """`seed` (32 bytes) makes keys reproducible for tests; real use leaves it None."""
        if seed is None:
            self._sign, self._dh = Ed25519PrivateKey.generate(), X25519PrivateKey.generate()
        else:
            self._sign = Ed25519PrivateKey.from_private_bytes(hashlib.sha256(b'sign' + seed).digest())
            self._dh = X25519PrivateKey.from_private_bytes(hashlib.sha256(b'dh' + seed).digest())
        self.pub = self._sign.public_key().public_bytes(*RAW).hex()
        self.dh_pub = self._dh.public_key().public_bytes(*RAW).hex()

    def sign(self, frame):
        frame = dict(frame)
        frame['sig'] = self._sign.sign(canon(frame)).hex()
        return frame

    # -- sealed messages ---------------------------------------------------------------------
    def seal(self, to_pub, to_dh_pub, text, seq, copies=L_MAX, urgent=False, expiry_min=360,
             _eph_seed=None):
        eph = (X25519PrivateKey.generate() if _eph_seed is None else
               X25519PrivateKey.from_private_bytes(hashlib.sha256(b'eph' + _eph_seed).digest()))
        shared = eph.exchange(X25519PublicKey.from_public_bytes(bytes.fromhex(to_dh_pub)))
        head = {'type': 'msg', 'from': self.pub, 'to': to_pub, 'seq': seq, 'copies': copies,
                'urgent': bool(urgent), 'expiry_min': expiry_min,
                'eph': eph.public_key().public_bytes(*RAW).hex()}
        key = HKDF(hashes.SHA256(), 32, None, b'covenant-messenger-v1').derive(shared)
        nonce = os.urandom(12) if _eph_seed is None else hashlib.sha256(b'n' + _eph_seed).digest()[:12]
        head['nonce'] = nonce.hex()
        head['ct'] = ChaCha20Poly1305(key).encrypt(nonce, text.encode(), canon(head)).hex()
        frame = self.sign(head)
        frame['id'] = msg_id(frame)
        return frame

    def open(self, frame):
        """Returns the text, or None if the frame is not for us, forged or altered."""
        if frame.get('type') != 'msg' or frame.get('to') != self.pub:
            return None
        if not verify_sig(frame['from'], canon(_no_id(frame)), frame.get('sig', '')):
            return None
        head = {k: v for k, v in frame.items() if k not in ('sig', 'id', 'ct')}
        try:
            shared = self._dh.exchange(X25519PublicKey.from_public_bytes(bytes.fromhex(frame['eph'])))
            key = HKDF(hashes.SHA256(), 32, None, b'covenant-messenger-v1').derive(shared)
            return ChaCha20Poly1305(key).decrypt(bytes.fromhex(frame['nonce']),
                                                 bytes.fromhex(frame['ct']), canon(head)).decode()
        except (InvalidTag, ValueError):
            return None

    def ack(self, frame):
        return self.sign({'type': 'ack', 'msg': frame['id'], 'by': self.pub})


def _no_id(frame):
    return {k: v for k, v in frame.items() if k != 'id'}


def msg_id(frame):
    return hashlib.sha256(canon(_no_id(frame))).hexdigest()[:32]


class Carrier:
    """A device's store of copies for the messages it carries, with signed grants."""

    def __init__(self, identity):
        self.me = identity
        self.recv = {}          # msg id -> copies ever received (origin budget or grants)
        self.given = {}         # msg id -> copies ever given
        self.k = {}             # msg id -> number of grants made

    def holding(self, mid):
        return self.recv.get(mid, 0) - self.given.get(mid, 0)

    def originate(self, frame):
        self.recv[frame['id']] = frame['copies']

    def offer(self, mid, other):
        """Meet `other`: returns a signed grant frame, or None if the rule moves nothing."""
        x, y = self.holding(mid), other.holding(mid)
        t = grant_amount(x, y)
        if t == 0:
            return None
        g = self.me.sign({'type': 'grant', 'msg': mid, 'giver': self.me.pub,
                          'receiver': other.me.pub, 'k': self.k.get(mid, 0),
                          'recv': self.recv[mid], 'given': self.given.get(mid, 0), 'y': y, 't': t})
        self.given[mid] = self.given.get(mid, 0) + t
        self.k[mid] = self.k.get(mid, 0) + 1
        other.recv[mid] = other.recv.get(mid, 0) + t
        return g


# ---------------------------------------------------------------------------------------------
# Kind Delivery
# ---------------------------------------------------------------------------------------------
QUEUED, CARRIED, DELIVERED, EXPIRED = 'queued', 'carried', 'delivered', 'expired'


class Outbox:
    """Sender-side status. DELIVERED is reachable only through a verified acknowledgement."""

    def __init__(self):
        self.state, self.frames = {}, {}

    def queued(self, frame):
        self.frames[frame['id']] = frame
        self.state[frame['id']] = QUEUED

    def handed_to_relay(self, mid):
        if self.state.get(mid) == QUEUED:
            self.state[mid] = CARRIED

    def on_ack(self, ack):
        f = self.frames.get(ack.get('msg'))
        if f and ack.get('by') == f['to'] and verify_sig(f['to'], canon(ack), ack.get('sig', '')):
            self.state[f['id']] = DELIVERED
            return True
        return False

    def on_expiry(self, mid):
        if self.state.get(mid) in (QUEUED, CARRIED):
            self.state[mid] = EXPIRED


def honest_estimate(devices, table):
    """(median, 90th percentile) minutes from the recorded simulation, or None for 'unknown'.
    `table` is the 'rows' list of sim/relay_results.json. Never extrapolates."""
    for row in table:
        if row['n'] == devices:
            r = row['relay']
            return (r['median_latency_min'], r['p90_latency_min'])
    return None


class Inbox:
    """Recipient-side notification policy: quiet hours, urgency budget, receipt consent."""

    def __init__(self, quiet=(22 * 60, 7 * 60), urgent_tokens=2, read_receipts=False):
        self.quiet, self.grant, self.read_receipts = quiet, urgent_tokens, read_receipts
        self.tokens, self.spent, self.held = {}, {}, []

    def in_quiet(self, minute):
        a, b = self.quiet
        return (a <= minute or minute < b) if a > b else (a <= minute < b)

    def arrive(self, sender, urgent, minute):
        """Returns 'notify' or 'hold'. An urgent message spends one of the sender's tokens."""
        self.tokens.setdefault(sender, self.grant)
        self.spent.setdefault(sender, 0)
        if not self.in_quiet(minute):
            return 'notify'
        if urgent and self.tokens[sender] > 0:
            self.tokens[sender] -= 1
            self.spent[sender] += 1
            return 'notify'
        self.held.append(sender)
        return 'hold'

    def new_day(self):
        for s in self.tokens:
            self.tokens[s] += self.spent[s]
            self.spent[s] = 0

    def receipt_allowed(self):
        return self.read_receipts
