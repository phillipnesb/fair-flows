"""Covenant Messenger: sealed messages, signed copy grants and the "Kind Delivery" rules. It is a
library, not an app: nothing here carries a frame from one device to another, keeps time or shows
anything on a screen.

Security. The text is encrypted to the recipient and the frame is signed by the sender, with
Ed25519, X25519, HKDF-SHA256 and ChaCha20-Poly1305 from the `cryptography` package. The way they
are combined was made up for this library and has had no security review: do not rely on it. Only
the text is hidden. Whoever carries a frame can read who it is from, who it is for, its number,
its copy budget, whether it is urgent, when it expires and how long the text is.

Copy grants. A message starts with a budget of copies. When two carriers meet, the one with more
hands over the amount that the guarded move gives with floor 1, and signs a grant that says so,
for the witness (covenant_witness.py) to check. Lean proves about this amount that it leaves the
giver a copy and does not pass the midpoint (System.grant_keeps_one, System.grant_le_half_gap).

Kind Delivery: five rules for being considerate, for the program that uses this code.
  1. Honest status: a message becomes DELIVERED only when an acknowledgement signed with the
     recipient's key arrives. Until then it is QUEUED, CARRIED or EXPIRED.
  2. Honest estimates: a delivery estimate is a figure from the recorded simulation, labelled as
     simulated. For a number of devices that was not simulated the answer is None: unknown.
  3. Quiet hours: a message that arrives in the recipient's quiet hours is held, and `release`
     hands it over after they end.
  4. Urgency is a budget: a sender on the recipient's contact list has a few urgent tokens a day,
     and only an urgent message that spends one gets through in quiet hours. A sender who is not
     on the list has none, so making new keys does not help.
  5. Consent: a read receipt is made only if the recipient has turned receipts on.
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
    """The hand-over rule, the guarded move with floor 1: min(max(x - 1, 0), half_gap(x, y))."""
    return min(max(x - 1, 0), half_gap(x, y))


def verify_sig(pub_hex, data, sig_hex):
    """Is this a good signature of `data`? Only lower-case hex counts, the spelling this code
    writes. Otherwise one key could pass for two, and one signed frame for two."""
    try:
        pub, sig = bytes.fromhex(pub_hex), bytes.fromhex(sig_hex)
        if pub.hex() != pub_hex or sig.hex() != sig_hex:
            return False
        Ed25519PublicKey.from_public_bytes(pub).verify(sig, data)
        return True
    except (InvalidSignature, TypeError, ValueError):
        return False


class Identity:
    def __init__(self, seed=None):
        """`seed` (32 bytes) makes the keys reproducible, for tests only."""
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
        """`_eph_seed` is for tests only: the same seed twice means the same key and nonce."""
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
        """Returns the text, or None if the frame is not for us, or is forged, altered or
        malformed. A good signature shows which key signed, not who holds that key."""
        try:
            if frame['type'] != 'msg' or frame['to'] != self.pub or frame['id'] != msg_id(frame):
                return None
            if not verify_sig(frame['from'], canon(_no_id(frame)), frame['sig']):
                return None
            head = {k: v for k, v in frame.items() if k not in ('sig', 'id', 'ct')}
            shared = self._dh.exchange(X25519PublicKey.from_public_bytes(bytes.fromhex(frame['eph'])))
            key = HKDF(hashes.SHA256(), 32, None, b'covenant-messenger-v1').derive(shared)
            return ChaCha20Poly1305(key).decrypt(bytes.fromhex(frame['nonce']),
                                                 bytes.fromhex(frame['ct']), canon(head)).decode()
        except (InvalidTag, KeyError, TypeError, ValueError):
            return None

    def ack(self, frame):
        """A signed acknowledgement. The id is worked out again from the contents: the `id` field
        is not signed, and a relay could have put another message's id there."""
        return self.sign({'type': 'ack', 'msg': msg_id(frame), 'by': self.pub})


def _no_id(frame):
    return {k: v for k, v in frame.items() if k != 'id'}


def msg_id(frame):
    return hashlib.sha256(canon(_no_id(frame))).hexdigest()[:32]


class Carrier:
    """A device's count of the copies it holds of each message, with signed grants. Both devices
    of a meeting are objects in one program here, so the giver reads the other's count itself.
    Over a radio it would be told, and could be told wrong."""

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
    """Sender-side status. `on_ack` is the only way to DELIVERED."""

    def __init__(self):
        self.state, self.frames = {}, {}

    def queued(self, frame):
        self.frames[frame['id']] = frame
        self.state[frame['id']] = QUEUED

    def handed_to_relay(self, mid):
        if self.state.get(mid) == QUEUED:
            self.state[mid] = CARRIED

    def on_ack(self, ack):
        """Returns whether the acknowledgement counts: it must name a message sent from here and
        be signed with its recipient's key. One that comes after expiry still counts."""
        mid = ack.get('msg')
        f = self.frames.get(mid) if isinstance(mid, str) else None
        if (f and ack.get('type') == 'ack' and ack.get('by') == f['to']
                and verify_sig(f['to'], canon(ack), ack.get('sig'))):
            self.state[mid] = DELIVERED
            return True
        return False

    def on_expiry(self, mid):
        if self.state.get(mid) in (QUEUED, CARRIED):
            self.state[mid] = EXPIRED


def honest_estimate(devices, table):
    """What the recorded simulation gives for this number of devices, labelled as simulated, or
    None (unknown) if it was not simulated: nothing is read off between the rows. `table` is the
    'rows' list of sim/relay_results.json."""
    for row in table:
        if row['n'] == devices:
            r = row['relay']
            return {'median_min': r['median_latency_min'], 'p90_min': r['p90_latency_min'],
                    'basis': 'simulated, not measured'}
    return None


class Inbox:
    """Decides whether a message notifies the recipient or is held. The caller has opened the
    frame first, says what minute of the day it is (0 to 1439), and says when a day begins.
    `contacts` lists the sender keys that get urgent tokens."""

    def __init__(self, quiet=(22 * 60, 7 * 60), urgent_tokens=2, read_receipts=False, contacts=()):
        self.quiet, self.read_receipts = quiet, read_receipts
        self.tokens = {sender: urgent_tokens for sender in contacts}
        self.spent = {sender: 0 for sender in contacts}
        self.seen, self.held = set(), []

    def in_quiet(self, minute):
        a, b = self.quiet
        return (a <= minute or minute < b) if a > b else (a <= minute < b)

    def arrive(self, frame, minute):
        """Returns 'notify', 'hold', or 'seen' for another copy of a message that came before. An
        urgent message that comes in quiet hours spends one of its sender's tokens, if any."""
        if frame['id'] in self.seen:
            return 'seen'
        self.seen.add(frame['id'])
        if not self.in_quiet(minute):
            return 'notify'
        sender = frame['from']
        if frame['urgent'] and self.tokens.get(sender, 0) > 0:
            self.tokens[sender] -= 1
            self.spent[sender] += 1
            return 'notify'
        self.held.append(frame)
        return 'hold'

    def release(self, minute):
        """Returns the held messages in the order they came, once each. In quiet hours: none."""
        if self.in_quiet(minute):
            return []
        held, self.held = self.held, []
        return held

    def new_day(self):
        """Every contact gets its spent tokens back."""
        for s in self.tokens:
            self.tokens[s] += self.spent[s]
            self.spent[s] = 0

    def receipt(self, me, frame):
        """A read receipt signed by `me`, or None unless the recipient has turned receipts on."""
        if not self.read_receipts:
            return None
        return me.sign({'type': 'read', 'msg': msg_id(frame), 'by': me.pub})
