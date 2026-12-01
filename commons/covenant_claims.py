"""Covenant Claims: the witness pattern for signed measurements (trees planted, hectares
protected, kilowatt-hours delivered). Needs the `cryptography` package for Ed25519 signatures.

A claim is a signed statement {site, metric, period, value, by}. The assessment is a pure
function of the set of validly signed claims, identical for every observer:

  contradicted   one signer signed two different values for the same site, metric and period,
                 or two signers' values differ by more than the tolerance
  verified       at least `quorum` different signers agree within the tolerance
  unverifiable   fewer than `quorum` signers, and nothing contradicts

It judges signed data only. It cannot tell whether a measurement matches the ground; that needs
independent measurers, which is what the quorum asks for. Collusion between measurers is not
detected.
"""
import hashlib, json
from covenant_messenger import canon, verify_sig


def sign_claim(identity, site, metric, period, value):
    return identity.sign({'type': 'measure', 'site': site, 'metric': metric, 'period': period,
                          'value': value, 'by': identity.pub})


def assess_claims(claims, quorum=2, tolerance=0):
    groups, bad, seen = {}, 0, set()
    for c in sorted(claims, key=lambda c: json.dumps(c, sort_keys=True)):
        key = json.dumps(c, sort_keys=True)
        if key in seen:
            continue
        seen.add(key)
        try:
            ok = (c['type'] == 'measure' and isinstance(c['value'], int)
                  and verify_sig(c['by'], canon(c), c.get('sig', '')))
        except (KeyError, TypeError, ValueError):
            ok = False
        if not ok:
            bad += 1
            continue
        groups.setdefault((c['site'], c['metric'], c['period']), {}).setdefault(c['by'], set()).add(c['value'])
    out = []
    for (site, metric, period) in sorted(groups):
        by = groups[(site, metric, period)]
        evidence = [f'{s[:8]} signed {len(v)} different values' for s, v in sorted(by.items()) if len(v) > 1]
        values = sorted(v for vs in by.values() for v in vs)
        if not evidence and values[-1] - values[0] > tolerance:
            evidence.append(f'signers disagree: {values[0]} to {values[-1]}')
        verdict = ('contradicted' if evidence else 'verified' if len(by) >= quorum else 'unverifiable')
        out.append({'site': site, 'metric': metric, 'period': period, 'verdict': verdict,
                    'signers': len(by), 'low': values[0], 'high': values[-1], 'evidence': evidence})
    result = {'claims': out, 'ignored': bad}
    result['report_hash'] = hashlib.sha256(json.dumps(result, sort_keys=True).encode()).hexdigest()
    return result
