#!/usr/bin/env python3
"""Tests for the commons toolkit. The rule behind each tool is checked on randomised cases. Checks
marked "a stated limit" confirm a limit that the program's own text admits.
  python3 commons/tests.py          # all (signed claims need the `cryptography` package)
  python3 commons/tests.py core     # standard library only
Deterministic. Exit 0 = all passed; exit 3 = core passed, signed-claims part skipped."""
import os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'system'))
import covenant_commons as C

n_checks = 0
def check(cond, what):
    global n_checks
    if not cond:
        raise SystemExit(f'FAILED: {what}')
    n_checks += 1


def core():
    rng = random.Random(3)
    # fair shares (Abstract.sweep_reaches_profile)
    for _ in range(300):
        n = rng.randrange(1, 9); total = rng.randrange(0, 500)
        sh = C.fair_shares(total, [f'p{i}' for i in range(n)])
        check(sum(sh.values()) == total and set(sh.values()) <= {total // n, total // n + 1}, 'fair shares')
        check(sum(v == total // n + 1 for v in sh.values()) == total % n, 'exactly total mod n extras')
    check(C.fair_shares(100, ['ana', 'ben', 'chi']) == C.fair_shares(100, ['ana', 'ben', 'chi']), 'deterministic')
    check(C.fair_shares(5, ['ana', 'ben', 'chi']) != C.fair_shares(5, ['chi', 'ben', 'ana']), 'the order of the names decides who gets the extra units')
    for bad in ([], ['a', 'a']):
        try: C.fair_shares(5, bad); check(False, 'bad input rejected')
        except ValueError: check(True, 'bad input rejected')
    # formulas
    check(C.reserve_needed(5, 3) == 8 and [C.minimal_sanction(4, 5, r) for r in range(3)] == [4, 0, 0], 'F6, F7')
    check([C.minimal_sanction(9, 5, r) for r in range(3)] == [9, 4, 0], 'F7 second example')
    for _ in range(200):                      # defect once and lose the rest, against caring to the end
        S, B, r = rng.randrange(0, 60), rng.randrange(1, 20), rng.randrange(0, 5); P = C.minimal_sanction(S, B, r)
        gain = lambda penalty: B + max(S - penalty, 0) - (1 + r) * B
        check(gain(P) <= 0 and (P == 0 or (gain(P) == 0 and gain(P - 1) > 0)), 'F7: no gain at this penalty, a gain at any smaller one')
    ring = [(i, (i + 1) % 8) for i in range(8)]
    check(C.max_final_gap(range(8), ring) == 4 and C.max_final_gap(range(3), [(0, 1)]) is None, 'F5 diameter')
    # microgrid: lossless and lossy (Commons.lossy_ledger, lossy_floor, lossy_pair_descent)
    for _ in range(300):
        n = rng.randrange(2, 9); reserve = rng.randrange(0, 20)
        charge = {i: reserve + rng.randrange(0, 200) for i in range(n)}
        lines = [(i, i + 1) for i in range(n - 1)] + ([(0, n - 1)] if n > 2 and rng.random() < 0.5 else [])
        g = C.Microgrid(charge, lines, reserve); g.balance()
        check(sum(g.h.values()) == g.total0 and g.lost == 0, 'lossless grid conserves the total')
        check(min(g.h.values()) >= reserve, 'every home keeps its reserve')
        check(max(g.h.values()) - min(g.h.values()) <= C.max_final_gap(g.nodes, lines), 'final gap within the diameter (F5)')
        div = rng.choice([5, 7, 10, 20])
        q0 = sum(v * v for v in charge.values())
        g2 = C.Microgrid(charge, lines, reserve, loss_div=div); g2.balance()
        check(sum(g2.h.values()) + g2.lost == g2.total0, 'lossy ledger: after + lost = before')
        check(sum(g2.h.values()) <= g2.total0 and min(g2.h.values()) >= reserve, 'lossy grid never gains; reserve kept')
        check(sum(v * v for v in g2.h.values()) <= q0, 'lossy sharing never raises the sum of squares')
        low = {i: rng.randrange(0, 60) for i in range(n)}                 # some homes start below their reserve
        for loss in (None, div):
            g3 = C.Microgrid(low, lines, reserve, loss_div=loss); g3.balance()
            check(all(g3.h[i] >= min(low[i], reserve) for i in low), 'no home is taken below its reserve, and a home below it loses nothing')
    g = C.Microgrid({'a': 3, 'b': 0}, [('a', 'b')], 5); g.balance()
    check(g.h == {'a': 3, 'b': 0} and C.max_final_gap(g.nodes, g.lines) == 1, 'F5 needs everyone to start at the floor (a stated limit)')
    g = C.Microgrid({'a': 40, 'b': 0}, [('a', 'b')], 0, loss_div=1); g.balance()
    check(g.h == {'a': 40, 'b': 0} and g.lost == 0, 'nothing is sent into a line that would deliver nothing')
    g = C.Microgrid({i: 1000 if i == 0 else 0 for i in range(8)}, [(i, i + 1) for i in range(7)], 0, loss_div=2); g.balance()
    check(g.lost > 900, 'a lossy line of homes can lose most of the total (a stated limit)')
    # single lossy move against the Lean example
    t = C.amount(10, 40, 12); d = t - t // 7
    check((t, d, 40 - t, 12 + d, t - d) == (14, 12, 26, 24, 2), 'matches Commons.ex_lossy')
    # pool
    for _ in range(200):
        n = rng.randrange(2, 7); floor = rng.randrange(0, 30)
        members = {f'm{i}': floor + rng.randrange(0, 300) for i in range(n)}
        p = C.Pool(members, floor, reserve=50, worst_shock=30, worst_harm=10)
        check(p.reserve_ok and p.audit(), 'reserve rule satisfied (F6)')
        cs = p.checksum(); total = sum(p.h.values())
        p.share()
        check(sum(p.h.values()) == total and min(p.h.values()) >= floor, 'pool sharing conserves and keeps the minimum (F1)')
        check(p.checksum() == cs, 'sharing leaves the checksum unchanged (F9)')
        check(max(p.h.values()) - min(p.h.values()) <= 1, 'members end within one unit')
        check(p.shock('m0', 30) == 0, 'a shock within the reserve costs members nothing (F6)')
        check(p.audit(), 'ledger verifies and everything is accounted for')
        who, other = rng.sample(sorted(p.h), 2); p.h[who] += 1
        check(p.checksum() != (cs - 30) % (1 << 32) and not p.audit(), 'a single altered account is detected (F9)')
        p.h[other] -= 1
        check(p.checksum() == (cs - 30) % (1 << 32), 'units moved from one account to another leave the checksum as it was (a stated limit)')
        check(not p.audit(), 'but the audit finds a move that is not in the ledger')
        p.h[who] -= 1; p.h[other] += 1; check(p.audit(), 'put back, the books are right again')
        p.reserve += 1; check(not p.audit(), 'a reserve that does not match the ledger is found'); p.reserve -= 1
        p.ledger.entries[0]['floor'] = floor + 1
        check(not p.ledger.verify() and not p.audit(), 'an altered ledger entry is detected')
    p = C.Pool({'a': 50, 'b': 10}, 0, reserve=5, worst_shock=30)
    check(not p.reserve_ok and p.shock('a', 30) == 25 and p.audit(), 'an under-sized reserve is flagged, and the shortfall falls on the member')
    # F6: shocks use the reserve up, so it covers as many worst cases as it was sized for
    for _ in range(100):
        shock, harm, events = rng.randrange(1, 40), rng.randrange(0, 20), rng.randrange(1, 6)
        p = C.Pool({'a': 200, 'b': 200}, 100, C.reserve_needed(shock, harm, events), shock, harm)
        for _ in range(events):
            check(p.reserve_ok and p.shock(rng.choice('ab'), shock + harm) == 0, 'a reserve sized for this many worst cases pays each of them')
        check(not p.reserve_ok and p.shock('a', shock + harm) == shock + harm and p.audit(), 'and then it is spent, and says so')
    p = C.Pool({'a': 50, 'b': 10}, 10, reserve=C.reserve_needed(5, 0), worst_shock=5)
    check([p.shock('b', 5) for _ in range(2)] == [0, 5] and p.h['b'] < p.floor, 'a shock the reserve cannot pay takes a member below the floor (a stated limit)')
    check(p.shock('b', 99) == 5 and p.h['b'] == 0 and p.audit(), 'a member loses at most what it has')
    # steward (Commons.protected_never_decreases)
    for _ in range(300):
        users = {f'u{i}': rng.randrange(0, 100) for i in range(rng.randrange(2, 6))}
        eco = rng.randrange(0, 100); s = C.Steward(users, eco)
        names = sorted(users)
        pairs = [(rng.choice(names), rng.choice(names + [C.Steward.ECO])) for _ in range(12)]
        total = sum(users.values()) + eco
        out = s.trade(pairs)
        check(out[C.Steward.ECO] >= eco and sum(out.values()) == total, 'ecosystem share never decreases; nothing is created')
    try: C.Steward({'a': 9}, 5).trade([(C.Steward.ECO, 'a')]); check(False, 'drawing on the ecosystem is refused')
    except ValueError: check(True, 'drawing on the ecosystem is refused')
    # funding the floor (Reserve, Part IX)
    for _ in range(400):
        n = rng.randrange(1, 9); floor = rng.randrange(0, 40)
        h = {f'a{i}': rng.randrange(0, 120) for i in range(n)}
        need = C.shortfall(floor, h); excess = sum(max(x - floor, 0) for x in h.values())
        pay = C.levy(floor, h); after, draw = C.fund(floor, h)
        check(all(pay[k] <= max(h[k] - floor, 0) for k in h), 'no payer is pushed below the floor (levy_le_excess)')
        check(min(need, excess) - n <= sum(pay.values()) <= min(need, excess), 'levy within one unit per account of what is needed (levy_total_le, levy_total_ge)')
        check(min(after.values()) >= floor, 'after a round everyone is at the floor (fund_floor)')
        check(sum(after.values()) == sum(h.values()) + draw, 'total after = total before + backstop draw (fund_ledger)')
        check(0 <= draw <= max(need - excess, 0) + n, 'backstop pays the group gap plus rounding (backstopDraw_le)')
        check(excess > need or draw == need - excess, 'a short group draws exactly its gap (backstopDraw_of_short)')
        check(sum(h.values()) + need == n * floor + excess, 'total + shortfall = n x floor + excess (total_add_shortfall)')
        check((need <= excess) == (n * floor <= sum(h.values())), 'the excess covers the shortfall exactly when the total reaches n x floor (self_sufficient_iff)')
        check(sum(h.values()) > n * floor or draw == n * floor - sum(h.values()), 'a group below n x floor draws exactly the missing total (backstopDraw_of_short_total)')
        check(C.fund(floor, after) == (after, 0), 'a second round changes nothing and draws nothing (fund_of_floor, backstopDraw_fund)')
        if sum(h.values()) < n * floor:
            check(draw > 0, 'a group below n x floor cannot fund itself (short_total_leaves_someone_below)')
        res = rng.randrange(0, 60); top = C.largest_floor(h, res)
        check(C.shortfall(top, h) <= res < C.shortfall(top + 1, h), 'the largest floor is kept and one unit more is not (largest_kept_floor, next_floor_breaks)')
        c1, c2 = sorted((rng.randrange(0, 80), rng.randrange(0, 80)))
        check(C.shortfall(c1, h) <= C.shortfall(c2, h), 'raising the floor never lowers its price (shortfall_mono)')
        check((C.shortfall(floor, h) <= res) == (floor <= top), 'a floor is kept exactly when it is at most the largest kept floor (kept_of_le)')
        src = rng.choice(sorted(h)); g = C.spread(h, src)
        check(all(g[k] >= h[k] for k in h) and g[src] == h[src], 'copying takes from no one and the source keeps its own (spread_ge, spread_self)')
        check((min(g.values()) >= floor) == (h[src] >= floor), 'copying from a holder reaches the floor exactly when that holder is at it (spread_floor_iff)')
        check(max(g.values()) == max(h.values()), 'copying cannot create what nobody holds (spread_le)')
    try: C.largest_floor({'a': 5}, -1); check(False, 'a negative reserve is refused')
    except ValueError: check(True, 'a negative reserve is refused')
    rich = {**{f'a{i}': 1100 for i in range(100)}, 'z': 1}
    check(sum(C.levy(100, rich).values()) == 0 and C.fund(100, rich)[1] == 99, 'rounding can leave the whole shortfall to the backstop (a stated limit)')
    h = {'a': 40, 'b': 3, 'c': 12}
    check(C.spread(h, 'a') == {'a': 40, 'b': 40, 'c': 40}, 'matches Reserve.ex_spread')
    check(C.largest_floor(h, 5) == 8 and C.shortfall(8, h) == 5 and C.shortfall(9, h) == 6, 'matches Reserve.ex_largest_floor')
    check((C.shortfall(10, h), C.levy(10, h), C.fund(10, h)) == (7, {'a': 6, 'b': 0, 'c': 0}, ({'a': 34, 'b': 10, 'c': 12}, 1)), 'matches Reserve.ex_levy')


def claims():
    import covenant_messenger as M, covenant_claims as K
    rng = random.Random(4)
    ids = [M.Identity(seed=bytes([40 + i]) * 32) for i in range(4)]
    a = K.sign_claim(ids[0], 'north-ridge', 'trees', '2026-Q3', 1200)
    b = K.sign_claim(ids[1], 'north-ridge', 'trees', '2026-Q3', 1200)
    c = K.sign_claim(ids[2], 'north-ridge', 'trees', '2026-Q3', 1180)
    v = lambda cl, **kw: K.assess_claims(cl, **kw)['claims'][0]['verdict']
    check(v([a]) == 'unverifiable', 'one signer is not enough')
    check(v([a, b]) == 'verified', 'two different keys agree')
    check(v([a, b, c]) == 'contradicted' and v([a, b, c], tolerance=25) == 'verified', 'disagreement beyond tolerance is contradicted')
    check(v([a, b, K.sign_claim(ids[3], 'north-ridge', 'trees', '2026-Q3', 7)]) == 'contradicted', 'any key can dispute any claim (a stated limit)')
    twice = K.sign_claim(ids[0], 'north-ridge', 'trees', '2026-Q3', 5000)
    check(v([a, b, twice]) == 'contradicted' and v([twice, a], tolerance=10 ** 6) == 'contradicted', 'one signer, two values: contradicted')
    forged = dict(b); forged['value'] = 9999
    r = K.assess_claims([a, forged])
    check(r['ignored'] == 1 and r['claims'][0]['verdict'] == 'unverifiable', 'a forged claim proves nothing')
    capitals = ids[0].sign({**{k: x for k, x in a.items() if k != 'sig'}, 'by': ids[0].pub.upper()})
    r = K.assess_claims([a, capitals])
    check(r['ignored'] == 1 and r['claims'][0]['signers'] == 1, 'one key written in two ways is not two signers')
    allc = [a, b, c, twice]
    base = K.assess_claims(allc)['report_hash']
    for _ in range(20):
        sh = allc * 2; rng.shuffle(sh)
        check(K.assess_claims(sh)['report_hash'] == base, 'same claims, same report for every observer')
    check(v([a, a, a]) == 'unverifiable', 'repeating a claim does not add signers')
    junk = [forged, capitals, {'type': 'measure'}, 5, None, 'text']
    junk += [ids[0].sign({**a, field: wrong}) for field, wrong in (('site', ['x']), ('metric', 5), ('period', None), ('value', '1200'), ('value', 1200.0), ('value', True))]
    r = K.assess_claims(allc + junk)
    check(r['report_hash'] == base and r['ignored'] == len(junk), 'junk changes neither the verdicts nor the hash')
    check(K.assess_claims([a, b])['report_hash'] != base, 'other valid claims, another hash')


if __name__ == '__main__':
    core()
    if sys.argv[1:] == ['core']:
        print(f'{n_checks} checks passed (core)'); sys.exit(0)
    try:
        import cryptography  # noqa: F401
    except ImportError:
        print(f'{n_checks} checks passed (core); signed claims SKIPPED: the cryptography package is not installed')
        sys.exit(3)
    claims()
    print(f'{n_checks} checks passed (core, signed claims)')
