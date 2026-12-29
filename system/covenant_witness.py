"""Covenant Witness: sorts what signed relay frames say into verified, unverifiable and
contradicted. It reads the frames it is given, as a list or as lines of JSON, and intercepts
nothing: use it on traffic you operate or are authorised to observe.

It judges copy grants and acknowledgements only: who says they granted what, whether the grants
follow the copy rules and agree with each other, and whether the recipient's key acknowledged the
message. The text is encrypted, and whether it is true is not judged.

Verdicts per message:
  contradicted   a signed frame breaks a copy rule, or two signed frames cannot both be right
  verified       the message was shown, every grant shown follows the rules, and the grants
                 shown account for all the copies their givers say they received
  unverifiable   nothing is contradicted, but the message or some of those grants were not shown

What an observer can rely on (a valid frame is well formed and has a good signature):
  * the `messages` part of the report depends only on the set of valid frames: not on their
    order, on repeats, on frames that are not valid, on a clock or on who is asking;
    `report_hash` covers that part and nothing else, so two observers with the same valid frames
    get the same hash, whatever junk or questions either of them was also sent;
  * showing more frames never takes back `contradicted`. The other two verdicts can change.

What it cannot do:
  * a relay that says it received more copies than it did, up to the budget, is `unverifiable`,
    exactly like one whose frames were not all shown: the witness cannot tell the two apart;
  * a grant gives the receiver's count as the giver was told it, and nobody signs for that count;
  * `contradicted` is about the frames, not about who is to blame: anyone can sign a faulty grant
    for any message, and a device that truthfully signs that it broke a rule is `contradicted`
    too. The evidence names the key that signed;
  * a signature shows which key signed, and one person can hold many keys.
This code has had no security review.
"""
import hashlib, json, sys

L_MAX = 8

# type -> the key that must have signed it, and the fields it must have
FRAMES = {
    'msg': ('from', {'from': str, 'to': str, 'copies': int}),
    'grant': ('giver', {'msg': str, 'giver': str, 'receiver': str, 'k': int, 'recv': int,
                        'given': int, 'y': int, 't': int}),
    'ack': ('by', {'msg': str, 'by': str}),
}


def canon(obj):
    return json.dumps({k: v for k, v in obj.items() if k != 'sig'}, sort_keys=True,
                      separators=(',', ':')).encode()


def half_gap(x, y):
    return (x - y) // 2 if y + 2 <= x else 0


def _default_verify():
    from covenant_messenger import verify_sig
    return verify_sig


def signed_content(f, verify):
    """The bytes that were signed, or None if this is not a well-formed frame with a good
    signature. A message's `id` is not among them: it is worked out from the rest."""
    kind = f.get('type') if isinstance(f, dict) else None
    if not isinstance(kind, str) or kind not in FRAMES:
        return None
    signer, fields = FRAMES[kind]
    if not all(type(f.get(name)) is wanted for name, wanted in fields.items()):
        return None
    content = canon({k: v for k, v in f.items() if k != 'id'} if kind == 'msg' else f)
    return content if verify(f[signer], content, f.get('sig')) else None


def faults(g, budget):
    """The copy rules that a grant breaks by its own numbers. A giver with x copies who meets a
    receiver with y must give exactly the amount of the guarded move with floor 1."""
    who = f'{g["giver"][:8]} grant {g["k"]}'
    x, y, t = g['recv'] - g['given'], g['y'], g['t']
    due = min(max(x - 1, 0), half_gap(x, y))
    if t < 1 or y < 0 or g['given'] < 0:
        yield f'{who} has impossible counts'
    if x > budget:
        yield f'{who} claims to hold {x} copies of a budget of {budget}'
    if t > x - 1:
        yield f'{who} does not keep one copy'
    if 2 * t > x - y:
        yield f'{who} passes the midpoint'
    if t < due:
        yield f'{who} gives {t} where the rule gives {due}'


def judge(origin, grants):
    """(verdict, evidence) for one message: its own frame, or None, and the grants shown."""
    budget = origin['copies'] if origin else L_MAX
    evidence = set() if 1 <= budget <= L_MAX else {f'origin budget {budget} outside 1..{L_MAX}'}
    received, numbered = {}, {}
    if origin:
        received[origin['from']] = budget
    for g in grants:
        received[g['receiver']] = received.get(g['receiver'], 0) + g['t']
        numbered.setdefault(g['giver'], {}).setdefault(g['k'], []).append(g)
        evidence.update(faults(g, budget))
    for giver, by_number in numbered.items():
        who, last = giver[:8], None
        for k in sorted(by_number):
            g = by_number[k][0]
            if len(by_number[k]) > 1:
                evidence.add(f'{who} signed {len(by_number[k])} different grants numbered {k}')
            if last and (g['given'] < last['given'] + last['t'] or g['recv'] < last['recv']):
                evidence.add(f'{who} grants {last["k"]} and {k} reuse copies')
            last = g
    backed = origin and all(g['recv'] <= received.get(g['giver'], 0) for g in grants)
    verdict = 'contradicted' if evidence else 'verified' if backed else 'unverifiable'
    return verdict, sorted(evidence)


def assess(frames, verify=None):
    """`frames`: messages, grants and acknowledgements, and unsigned questions of the form
    {'type': 'claim', 'claim': 'delivered', 'msg': id}, which are answered under `claims`:
    `verified` if the recipient's key acknowledged that message, otherwise `unverifiable`."""
    verify = verify or _default_verify()
    origins, grants, acks, claims, ignored = {}, {}, {}, {}, set()
    for f in frames:
        content = signed_content(f, verify)
        if content is None:
            text = json.dumps(f, sort_keys=True)
            if isinstance(f, dict) and f.get('type') == 'claim':
                claims[text] = f
            else:
                ignored.add(text)
        elif f['type'] == 'msg':
            origins[hashlib.sha256(content).hexdigest()[:32]] = f
        elif f['type'] == 'grant':
            grants.setdefault(f['msg'], {})[content] = f       # one signed content is one grant
        else:
            acks.setdefault(f['msg'], set()).add(f['by'])
    messages = {}
    for mid in sorted(set(origins) | set(grants)):
        origin, shown = origins.get(mid), grants.get(mid, {})
        verdict, evidence = judge(origin, [shown[c] for c in sorted(shown)])
        messages[mid] = {'verdict': verdict, 'evidence': evidence, 'grants_shown': len(shown),
                         'acknowledged': bool(origin) and origin['to'] in acks.get(mid, set())}
    answers = []
    for _, c in sorted(claims.items()):
        mid = c.get('msg')
        known = messages.get(mid, {}) if isinstance(mid, str) else {}
        ok = c.get('claim') == 'delivered' and known.get('acknowledged', False)
        answers.append({'claim': str(c.get('claim')), 'msg': mid,
                        'verdict': 'verified' if ok else 'unverifiable'})
    digest = hashlib.sha256(json.dumps(messages, sort_keys=True).encode()).hexdigest()
    return {'messages': messages, 'report_hash': digest, 'claims': answers,
            'ignored_frames': len(ignored)}


def read_lines(lines):
    """One frame from each line of JSON. A line that cannot be read becomes a string, which
    `assess` ignores and counts."""
    for line in lines:
        if line.strip():
            try:
                yield json.loads(line)
            except (ValueError, RecursionError):
                yield str(line)


if __name__ == '__main__':          # usage: python3 covenant_witness.py < frames.jsonl
    json.dump(assess(read_lines(sys.stdin.buffer)), sys.stdout, indent=1, sort_keys=True)
    print()
