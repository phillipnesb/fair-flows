"""Covenant Witness: a lightweight agent that listens to relay traffic and reports, for any
independent observer, which claims are verified, unverifiable or contradicted.

Scope: it assesses *protocol claims* that can be checked from signed frames (who granted what,
whether a message was really delivered, whether the proved copy rules were followed). It does
not judge whether the content of a message is true: content is end-to-end encrypted. Use it on
traffic you operate or are authorised to observe; it reads frames it is given (a file, a pipe,
a kernel tap) and never intercepts anything itself.

Observer-agnostic by construction:
  * the assessment is a pure function of the SET of valid frames seen (order and duplicates do
    not matter), with no clock, randomness or hidden state;
  * two observers with the same frames produce byte-identical reports (same report hash);
  * verdicts rest only on signatures and arithmetic anyone can re-check, never on who observes;
  * a CONTRADICTED verdict is a proof (signed statements that cannot all be true) and therefore
    survives any further evidence; frames with bad signatures prove nothing and are ignored.

Verdicts per message:  verified      every observed claim is signed, rule-abiding and backed
                       unverifiable  nothing contradicts, but backing frames were not observed
                       contradicted  signed frames break a proved rule or conflict
"""
import hashlib, json, sys

L_MAX = 8


def canon(obj):
    return json.dumps({k: v for k, v in obj.items() if k != 'sig'}, sort_keys=True,
                      separators=(',', ':')).encode()


def _default_verify():
    from covenant_messenger import verify_sig
    return verify_sig


def assess(frames, verify=None):
    verify = verify or _default_verify()
    seen, origins, grants, acks, claims, bad = set(), {}, {}, {}, [], 0
    problems = {}                                   # msg -> sorted set of contradiction strings

    def flag(mid, why):
        problems.setdefault(mid, set()).add(why)

    for f in sorted(frames, key=lambda f: json.dumps(f, sort_keys=True)):
        key = json.dumps(f, sort_keys=True)
        if key in seen:
            continue
        seen.add(key)
        t = f.get('type')
        try:
            if t == 'msg':
                body = {k: v for k, v in f.items() if k != 'id'}
                if not verify(f['from'], canon(body), f.get('sig', '')):
                    bad += 1; continue
                mid = hashlib.sha256(canon(body)).hexdigest()[:32]
                origins.setdefault(mid, f)
                if not (isinstance(f['copies'], int) and 1 <= f['copies'] <= L_MAX):
                    flag(mid, f'origin budget {f["copies"]} outside 1..{L_MAX}')
            elif t == 'grant':
                if not verify(f['giver'], canon(f), f.get('sig', '')):
                    bad += 1; continue
                grants.setdefault(f['msg'], []).append(f)
            elif t == 'ack':
                if not verify(f['by'], canon(f), f.get('sig', '')):
                    bad += 1; continue
                acks.setdefault(f['msg'], set()).add(f['by'])
            elif t == 'claim':
                claims.append(f)
            else:
                bad += 1
        except (KeyError, TypeError, ValueError):
            bad += 1

    report = {}
    for mid in sorted(set(origins) | set(grants)):
        gs = grants.get(mid, [])
        origin = origins.get(mid)
        budget = origin['copies'] if origin else L_MAX
        checks = passed = 0
        backed = origin is not None
        incoming = {}
        for g in gs:
            incoming[g['receiver']] = incoming.get(g['receiver'], 0) + g['t']
        by_giver = {}
        for g in gs:
            by_giver.setdefault(g['giver'], {}).setdefault(g['k'], []).append(g)
        for giver in sorted(by_giver):
            ks = by_giver[giver]
            prev = None
            for k in sorted(ks):
                if len(ks[k]) > 1:
                    flag(mid, f'{giver[:8]} signed {len(ks[k])} different grants numbered {k}')
                for g in ks[k]:
                    x = g['recv'] - g['given']
                    rules = [g['t'] >= 1, g['t'] <= x - 1, 2 * g['t'] <= x - g['y'],
                             x <= budget, g['given'] >= 0, g['y'] >= 0]
                    checks += len(rules); passed += sum(rules)
                    if not rules[1]: flag(mid, f'{giver[:8]} grant {k} does not keep one copy')
                    if not rules[2]: flag(mid, f'{giver[:8]} grant {k} passes the midpoint')
                    if not rules[0] or not rules[4] or not rules[5]:
                        flag(mid, f'{giver[:8]} grant {k} has impossible counts')
                    if not rules[3]: flag(mid, f'{giver[:8]} claims to hold {x} copies of a budget of {budget}')
                    have = incoming.get(giver, 0) + (budget if origin and origin['from'] == giver else 0)
                    if g['recv'] > have:
                        backed = False
                g = ks[k][0]
                if prev is not None:
                    checks += 1
                    if g['given'] >= prev['given'] + prev['t'] and g['recv'] >= prev['recv']:
                        passed += 1
                    else:
                        flag(mid, f'{giver[:8]} grants {prev["k"]} and {k} reuse copies')
                prev = g
        delivered = bool(origin) and origin['to'] in acks.get(mid, set())
        verdict = ('contradicted' if mid in problems else 'verified' if backed else 'unverifiable')
        report[mid] = {'verdict': verdict, 'delivered_proved': delivered,
                       'checks_passed': passed, 'checks_total': checks,
                       'evidence': sorted(problems.get(mid, []))}
    out_claims = []
    for c in sorted(claims, key=lambda c: json.dumps(c, sort_keys=True)):
        if c.get('claim') == 'delivered':
            ok = report.get(c.get('msg'), {}).get('delivered_proved', False)
            out_claims.append({'claim': 'delivered', 'msg': c.get('msg'),
                               'verdict': 'verified' if ok else 'unverifiable'})
        else:
            out_claims.append({'claim': str(c.get('claim')), 'msg': c.get('msg'),
                               'verdict': 'unverifiable'})
    result = {'messages': report, 'claims': out_claims, 'ignored_frames': bad}
    result['report_hash'] = hashlib.sha256(json.dumps(result, sort_keys=True).encode()).hexdigest()
    return result


if __name__ == '__main__':          # usage: python3 covenant_witness.py < frames.jsonl
    frames = [json.loads(line) for line in sys.stdin if line.strip()]
    json.dump(assess(frames), sys.stdout, indent=1, sort_keys=True)
    print()
