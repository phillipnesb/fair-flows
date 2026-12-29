"""Covenant Claims: the witness pattern for signed measurements (trees planted, hectares
protected, kilowatt-hours delivered). Needs the `cryptography` package for Ed25519 signatures.

A claim is a signed statement {site, metric, period, value, by}. For a given quorum and tolerance
the verdicts depend only on the set of validly signed claims, and `report_hash` covers the
verdicts and nothing else, so observers with the same valid claims get the same hash:

  contradicted   one key signed two different values for the same site, metric and period, or
                 two keys' values differ by more than the tolerance
  verified       at least `quorum` different keys agree within the tolerance
  unverifiable   fewer than `quorum` keys, and nothing contradicts

It compares signed numbers. It cannot tell whether a number matches the ground, and it counts
keys, not people: anyone can make new keys, to back a claim or to dispute one. Ask who holds the
keys. This code has had no security review.
"""
import hashlib, json
from covenant_messenger import canon, verify_sig


def sign_claim(identity, site, metric, period, value):
    return identity.sign({'type': 'measure', 'site': site, 'metric': metric, 'period': period,
                          'value': value, 'by': identity.pub})


def valid(c):
    """Is this a claim with every field in place and a good signature?"""
    return (isinstance(c, dict) and c.get('type') == 'measure' and type(c.get('value')) is int
            and all(isinstance(c.get(k), str) for k in ('site', 'metric', 'period', 'by'))
            and verify_sig(c['by'], canon(c), c.get('sig')))


def assess_claims(claims, quorum=2, tolerance=0):
    groups, ignored = {}, set()
    for c in claims:
        if valid(c):
            signed = groups.setdefault((c['site'], c['metric'], c['period']), {})
            signed.setdefault(c['by'], set()).add(c['value'])
        else:
            ignored.add(json.dumps(c, sort_keys=True))
    out = []
    for (site, metric, period), by in sorted(groups.items()):
        evidence = [f'{s[:8]} signed {len(v)} different values' for s, v in sorted(by.items()) if len(v) > 1]
        values = sorted(v for vs in by.values() for v in vs)
        if not evidence and values[-1] - values[0] > tolerance:
            evidence.append(f'signers disagree: {values[0]} to {values[-1]}')
        verdict = ('contradicted' if evidence else 'verified' if len(by) >= quorum else 'unverifiable')
        out.append({'site': site, 'metric': metric, 'period': period, 'verdict': verdict,
                    'signers': len(by), 'low': values[0], 'high': values[-1], 'evidence': evidence})
    digest = hashlib.sha256(json.dumps(out, sort_keys=True).encode()).hexdigest()
    return {'claims': out, 'report_hash': digest, 'ignored': len(ignored)}
