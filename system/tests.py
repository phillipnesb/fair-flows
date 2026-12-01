#!/usr/bin/env python3
"""Tests for the kernel, messenger and witness. Every proved rule from the Lean module
`CosmicCovenant.Applications.System` / `Relay` is asserted here on randomised runs.
  python3 system/tests.py            # all tests (messaging needs the `cryptography` package)
  python3 system/tests.py kernel     # kernel only: Python standard library
Deterministic (fixed seed). Exit status 0 = all passed."""
import json, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'report'))
import covenant_kernel as K
import mirror

n_checks = 0
def check(cond, what):
    global n_checks
    if not cond:
        raise SystemExit(f'FAILED: {what}')
    n_checks += 1


def kernel_tests():
    rng = random.Random(1)
    # the kernel's move is the Lean-tested reference move
    for _ in range(5000):
        n = rng.randrange(2, 6); c = rng.randrange(0, 4)
        f = {i: rng.randrange(0, 40) for i in range(n)}; u, v = rng.randrange(n), rng.randrange(n)
        g = dict(f); K.guarded_move(c, g, u, v)
        check(g == mirror.guarded_shift(c, f, u, v), 'kernel move = reference move')
    # disjoint moves commute (Parallel.guardedShift_comm)
    for _ in range(3000):
        c = rng.randrange(0, 4); f = {i: rng.randrange(0, 60) for i in range(6)}
        u, v, a, b = rng.sample(range(6), 4)
        g1 = dict(f); K.guarded_move(c, g1, u, v); K.guarded_move(c, g1, a, b)
        g2 = dict(f); K.guarded_move(c, g2, a, b); K.guarded_move(c, g2, u, v)
        check(g1 == g2, 'disjoint moves commute')
    # rebalance: conserved, floor kept, fair profile (System.rebalance_*)
    for _ in range(500):
        n = rng.randrange(1, 8); f = {i: rng.randrange(0, 200) for i in range(n)}
        S = sum(f.values()); g = dict(f); K.rebalance(0, g)
        check(sum(g.values()) == S, 'rebalance conserves')
        check(all(v in (S // n, S // n + 1) for v in g.values()), 'rebalance fair: floor(S/n) or +1')
        check(sum(v - S // n for v in g.values()) == S % n, 'exactly S mod n accounts get the extra credit')
        c = rng.randrange(0, 50); h = {i: c + rng.randrange(0, 100) for i in range(n)}; K.rebalance(c, h)
        check(min(h.values()) >= c, 'rebalance keeps the floor')

    def scenario():
        out = []
        def echo(me):
            while True:
                msg = yield ('recv',)
                if msg == 'stop': return
                out.append(('echo', msg))
        def greedy(me):                       # tries to hog the machine
            while True:
                yield ('yield',)
        def main(me):
            e = yield ('spawn', echo, 'echo')
            yield ('spawn', greedy, 'greedy')
            for i in range(5):
                yield ('send', e, i)
            yield ('send', 'not a capability', 'x')          # must be denied
            yield ('send', K.Capability(None, 2), 'x')        # forged: must be denied
            yield ('send', e, 'stop')
        k = K.Kernel(total_credits=60)
        seen = []; k.taps.append(seen.append)
        k.spawn(main, 'main')
        for _ in range(12):
            k.run_epoch()
            check(sum(k.credits.values()) == 60, 'credits conserved every epoch')
        return k, out, seen
    k1, out1, seen1 = scenario(); k2, out2, _ = scenario()
    check(k1.log_hash == k2.log_hash and out1 == out2, 'kernel is deterministic (same log hash)')
    check(out1 == [('echo', i) for i in range(5)], 'messages delivered in order despite a greedy task')
    check(sum(r['kind'] == 'denied' for r in k1.log) == 2, 'sends without a valid capability are denied')
    check(len(seen1) == len(k1.log), 'taps see every log record')
    shares = [r['credits'] for r in k1.log if r['kind'] == 'rebalance']
    check(all(max(s.values()) - min(s.values()) <= 1 for s in shares), 'every epoch starts with fair shares')
    return 'kernel'


def messaging_tests():
    import covenant_messenger as M, covenant_witness as W
    rng = random.Random(2)
    ids = [M.Identity(seed=bytes([i]) * 32) for i in range(7)]
    alice, bob = ids[0], ids[1]
    f = alice.seal(bob.pub, bob.dh_pub, 'meet at the north gate', seq=1, _eph_seed=b'a')
    check(bob.open(f) == 'meet at the north gate', 'recipient reads the message')
    check(ids[2].open(f) is None, 'nobody else can read it')
    for field in ('ct', 'seq', 'copies', 'urgent', 'to'):
        g = dict(f); g[field] = (g[field][:-1] + ('0' if g[field][-1] != '0' else '1')) if isinstance(g[field], str) else (not g[field] if isinstance(g[field], bool) else g[field] + 1)
        check(bob.open(g) is None, f'altered {field} is rejected')
    check('north gate' not in json.dumps(f), 'plaintext is not in the frame')

    # Kind Delivery
    out = M.Outbox(); out.queued(f)
    check(out.state[f['id']] == M.QUEUED, 'starts queued')
    out.handed_to_relay(f['id']); check(out.state[f['id']] == M.CARRIED, 'carried after hand-over')
    forged = ids[2].sign({'type': 'ack', 'msg': f['id'], 'by': bob.pub})
    check(not out.on_ack(forged) and out.state[f['id']] == M.CARRIED, 'forged ack never shows delivered')
    check(not out.on_ack(ids[2].ack(f)), 'ack from a non-recipient is rejected')
    check(out.on_ack(bob.ack(f)) and out.state[f['id']] == M.DELIVERED, 'real ack shows delivered')
    out.on_expiry(f['id']); check(out.state[f['id']] == M.DELIVERED, 'delivered is final')
    g = alice.seal(bob.pub, bob.dh_pub, 'x', seq=2, _eph_seed=b'b'); out.queued(g); out.on_expiry(g['id'])
    check(out.state[g['id']] == M.EXPIRED and not (out.on_ack(forged)), 'expiry is reported honestly')
    table = json.load(open(os.path.join(HERE, '..', 'sim', 'relay_results.json')))['rows']
    check(M.honest_estimate(10, table) == (55, 141) and M.honest_estimate(11, table) is None,
          'estimates come from the record; unknown outside it')
    box = M.Inbox(quiet=(22 * 60, 7 * 60), urgent_tokens=2)
    check(box.arrive('a', False, 12 * 60) == 'notify' and box.arrive('a', False, 23 * 60) == 'hold', 'quiet hours hold non-urgent')
    r = [box.arrive('a', True, 2 * 60) for _ in range(4)]
    check(r == ['notify', 'notify', 'hold', 'hold'], 'urgent overrides quiet hours only within the budget')
    check(box.tokens['a'] + box.spent['a'] == 2, 'urgent tokens conserved')
    box.new_day(); check(box.tokens['a'] == 2 and not box.receipt_allowed(), 'tokens return daily; receipts need consent')
    check(not M.Inbox(quiet=(60, 120)).in_quiet(30) and M.Inbox(quiet=(60, 120)).in_quiet(90), 'same-day quiet window')

    # relay runs with signed grants, watched by the witness
    def run(seed, n=6, meetings=60):
        r = random.Random(seed); cs = [M.Carrier(i) for i in ids[:n]]
        m = ids[0].seal(ids[n - 1].pub, ids[n - 1].dh_pub, 'hello', seq=seed, _eph_seed=bytes([seed]))
        cs[0].originate(m); frames = [m]; hand = 0
        for _ in range(meetings):
            u, v = r.sample(range(n - 1), 2)
            gr = cs[u].offer(m['id'], cs[v])
            if gr: frames.append(gr); hand += 1
            check(sum(c.holding(m['id']) for c in cs) == M.L_MAX, 'copies conserved (Relay.copies_conserved)')
            check(all(c.holding(m['id']) >= 1 for c in cs if c.recv.get(m['id'])), 'holders keep a copy (Relay.holders_keep_copies)')
        check(hand <= (64 - 64 // n) // 2, 'hand-overs within the proved bound (Relay.handoffs_le)')
        return m, frames, cs
    for seed in range(1, 21):
        m, frames, cs = run(seed)
        rep = W.assess(frames)
        check(rep['messages'][m['id']]['verdict'] == 'verified' and rep['ignored_frames'] == 0, 'honest run is verified')
        check(rep['messages'][m['id']]['checks_passed'] == rep['messages'][m['id']]['checks_total'], 'all rule checks pass')
        sh = list(frames) * 2; rng.shuffle(sh)
        check(W.assess(sh)['report_hash'] == rep['report_hash'], 'order and duplicates do not change the report')
        check(not rep['messages'][m['id']]['delivered_proved'], 'no delivery claimed without an ack')
        claim = {'type': 'claim', 'claim': 'delivered', 'msg': m['id']}
        check(W.assess(frames + [claim])['claims'][0]['verdict'] == 'unverifiable', 'unbacked delivered claim is unverifiable')
        check(W.assess(frames + [claim, ids[5].ack(m)])['claims'][0]['verdict'] == 'verified', 'delivered claim verified by the recipient ack')
        check(W.assess(frames + [claim, ids[3].ack(m)])['claims'][0]['verdict'] == 'unverifiable', 'ack by someone else proves nothing')
        if len(frames) > 2:
            sub = W.assess(frames[1:])['messages'][m['id']]['verdict']
            check(sub == 'unverifiable', 'missing origin: unverifiable, not contradicted')
        # attacks: each must be CONTRADICTED, and stay so under any extra or missing honest frames
        gs = [x for x in frames if x['type'] == 'grant']
        g0 = gs[0]; giver = next(i for i in ids if i.pub == g0['giver'])
        attacks = {
            'double-spend': giver.sign({**{k: v for k, v in g0.items() if k != 'sig'}, 'receiver': ids[6].pub}),
            'gives last copy': giver.sign({'type': 'grant', 'msg': m['id'], 'giver': giver.pub, 'receiver': ids[6].pub, 'k': 99, 'recv': 8, 'given': 7, 'y': 0, 't': 1}),
            'passes midpoint': giver.sign({'type': 'grant', 'msg': m['id'], 'giver': giver.pub, 'receiver': ids[6].pub, 'k': 98, 'recv': 8, 'given': 0, 'y': 4, 't': 3}),
            'inflated budget': giver.sign({'type': 'grant', 'msg': m['id'], 'giver': giver.pub, 'receiver': ids[6].pub, 'k': 97, 'recv': 20, 'given': 0, 'y': 0, 't': 10}),
            'reused copies': giver.sign({'type': 'grant', 'msg': m['id'], 'giver': giver.pub, 'receiver': ids[6].pub, 'k': g0['k'] + 1000, 'recv': g0['recv'], 'given': g0['given'], 'y': 0, 't': 1}),
        }
        for name, bad in attacks.items():
            check(W.assess(frames + [bad])['messages'][m['id']]['verdict'] == 'contradicted', f'{name} is contradicted')
            need = [m, g0, bad]
            for _ in range(3):
                extra = [x for x in frames if rng.random() < 0.5]
                check(W.assess(need + extra)['messages'][m['id']]['verdict'] == 'contradicted', f'{name} stays contradicted with other evidence')
        forged = dict(g0); forged['t'] = g0['t'] + 1
        rep2 = W.assess(frames + [forged])
        check(rep2['ignored_frames'] == 1 and rep2['messages'][m['id']]['verdict'] == 'verified', 'a frame with a bad signature proves nothing')
    big = ids[0].sign({'type': 'msg', 'from': ids[0].pub, 'to': ids[1].pub, 'seq': 9, 'copies': 64, 'urgent': False, 'expiry_min': 1, 'eph': '', 'nonce': '', 'ct': ''})
    check(list(W.assess([big])['messages'].values())[0]['verdict'] == 'contradicted', 'origin budget above the cap is contradicted')

    # everything together on the kernel: alice -> relay -> bob, with the witness tapping frames
    observed, inbox = [], []
    carriers = {i.pub: M.Carrier(i) for i in ids[:3]}
    def bob_task(me):
        while True:
            fr = yield ('recv',)
            if fr['type'] == 'msg':
                inbox.append(ids[2].open(fr)); observed.append(ids[2].ack(fr)); return
    def relay_task(bob_cap):
        def task(me):
            fr = yield ('recv',)
            yield ('send', bob_cap, fr)
        return task
    def alice_task(me):
        b = yield ('spawn', bob_task, 'bob')
        r = yield ('spawn', relay_task(b), 'relay')
        yield ('give', b, r)                 # without this the relay may not send to bob
        fr = ids[0].seal(ids[2].pub, ids[2].dh_pub, 'via relay', seq=1, _eph_seed=b'k')
        carriers[ids[0].pub].originate(fr); observed.append(fr)
        observed.append(carriers[ids[0].pub].offer(fr['id'], carriers[ids[1].pub]))
        yield ('send', r, fr)
    k = K.Kernel(total_credits=40); k.spawn(alice_task, 'alice'); k.run(50)
    rep = W.assess(observed + [{'type': 'claim', 'claim': 'delivered', 'msg': observed[0]['id']}])
    check(inbox == ['via relay'], 'message crosses the kernel through a relay task')
    check(rep['messages'][observed[0]['id']]['verdict'] == 'verified' and rep['claims'][0]['verdict'] == 'verified', 'witness verifies the end-to-end run and its delivery')
    return 'messaging'


if __name__ == '__main__':
    done = [kernel_tests()]
    if sys.argv[1:] != ['kernel']:
        try:
            import cryptography  # noqa: F401
        except ImportError:
            print(f'{n_checks} checks passed (kernel); messaging SKIPPED: the cryptography package is not installed')
            sys.exit(3)
        done.append(messaging_tests())
    print(f'{n_checks} checks passed ({", ".join(done)})')
