#!/usr/bin/env python3
"""Tests for the kernel, messenger and witness. What the Lean modules
`CosmicCovenant.Applications.System` and `Relay` prove about credits and copies is checked here on
randomised runs of the programs. The sequence numbers of `Relay` are not: no program here uses them.
Checks marked "a stated limit" confirm a limit that the program's own text admits.
  python3 system/tests.py            # all tests (messaging needs the `cryptography` package)
  python3 system/tests.py kernel     # kernel only: Python standard library
Deterministic (fixed seed). Exit status 0 = all passed."""
import hashlib, itertools, json, os, random, subprocess, sys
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


def raises(error, fn):
    try:
        fn()
    except error:
        return True
    return False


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
        # accounts below the floor, as every new task is when the floor is not 0
        low = {i: rng.choice((0, x)) for i, x in f.items()}; S = sum(low.values()); g = dict(low); K.rebalance(c, g)
        check(all(g[i] >= c for i in low if low[i] >= c), 'nobody at or above the floor is taken below it, whoever else is below')
        if S >= n * c:
            check(all(v in (S // n, S // n + 1) for v in g.values()), 'fair shares from any start, if the total covers the floor for all')

    def scenario():
        out = []
        def echo(me):
            while True:
                msg = yield ('recv',)
                if msg == 'stop': return
                out.append(('echo', msg))
        def greedy(me):                       # always wants to run
            while True:
                yield ('yield',)
        def main(me):
            e = yield ('spawn', echo, 'echo')
            yield ('spawn', greedy, 'greedy')
            for i in range(5):
                yield ('send', e, i)
            yield ('send', 'not a capability', 'x')          # must be denied
            yield ('send', K.Capability(2), 'x')              # the right number, but not the kernel's token: must be denied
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
    check(out1 == [('echo', i) for i in range(5)], 'messages delivered in order beside a task that always wants to run')
    check(sum(r['kind'] == 'denied' for r in k1.log) == 2, 'sends without a valid capability are denied')
    check(len(seen1) == len(k1.log), 'taps see every log record')
    shares = [r['credits'] for r in k1.log if r['kind'] == 'rebalance']
    check(all(max(s.values()) - min(s.values()) <= 1 for s in shares), 'every epoch starts with fair shares')

    # a task is taken on only if the total covers the floor, and one credit, for every account
    def busy(turns, i):
        def task(me):
            while True:
                turns[i] += 1
                yield ('yield',)
        return task
    for _ in range(300):
        total, floor = rng.randrange(0, 40), rng.randrange(0, 8); need = max(floor, 1)
        if total < need:
            check(raises(ValueError, lambda: K.Kernel(total, floor)), 'a total too small for the pool alone is refused')
            continue
        k = K.Kernel(total, floor); turns = [0] * 10; n = 1              # n accounts: the pool, then the tasks
        for i in range(10):
            enough = total >= (n + 1) * need
            check(raises(ValueError, lambda: k.spawn(busy(turns, i), str(i))) != enough, 'a task is refused exactly when the total is too small')
            n += enough
        for _ in range(3):
            before = list(turns); k.run_epoch()
            check(all(turns[i] > before[i] for i in range(n - 1)), 'every task runs in every epoch')
        held = [v for r in k.log if r['kind'] == 'rebalance' for v in r['credits'].values()]
        check(all(v in (total // n, total // n + 1) and v >= need for v in held), 'each rebalance gives S div n or one more, and never less than the floor')
    check(raises(ValueError, lambda: K.Kernel(10, -1)), 'a negative floor is refused')
    got = []
    def parent(me):
        got.append((yield ('spawn', busy([0], 0), 'first')))
        got.append((yield ('spawn', busy([0], 0), 'second')))
    k = K.Kernel(3); k.spawn(parent, 'parent'); k.run(9)
    check(isinstance(got[0], K.Capability) and got[1] is None and [r['op'] for r in k.log if r['kind'] == 'denied'] == ['spawn'],
          'a child the total does not cover is refused, and its parent goes on')

    # requests that are unknown, or have a part too few or too many, are refused and logged, the same way on every run
    def outcome(task):
        k = K.Kernel(40); k.spawn(task, 'task'); last = k.run(20)
        return last, [r['op'] for r in k.log if r['kind'] == 'denied'], k
    def asks(*requests):
        def task(me):
            for r in requests: yield r
        return task
    one, two = object(), object()                    # both alive, so at two different addresses
    check(outcome(asks((one,)))[0] == outcome(asks((two,)))[0], 'an unknown request leaves the same log on every run')
    check(outcome(asks(('spawn', busy([0], 0), one)))[0] == outcome(asks(('spawn', busy([0], 0), two)))[0], 'so does a task whose name is not text')
    odd = [(one,), 'recv', None, 5, (), ['recv'], ('jump', 1), ('send', 1), ('recv', 1), ('spawn', 1), ('give', 1, 2, 3), ('yield', 1)]
    check(outcome(asks(*odd))[1] == ['object'] + ['NoneType'] * 5 + ['jump', 'send', 'recv', 'spawn', 'give', 'yield'],
          'such requests are refused one by one, and the task goes on')

    # capabilities: only the kernel's own tokens count, and only for the mailboxes a task was given
    heard = []
    def listener(me):
        while True: heard.append((yield ('recv',)))
    foreign = K.Kernel(40).spawn(listener, 'elsewhere')
    def friend(me):
        ear, home = yield ('recv',)
        yield ('send', ear, 'too early')              # it has the token, but has not been given its use
        yield ('send', home, 'tried')
        yield ('recv',)
        yield ('send', ear, 'allowed')
    def boss(me):
        ear = yield ('spawn', listener, 'listener')
        pal = yield ('spawn', friend, 'friend')
        yield ('send', type(me)(1), 'copied')         # a token it made itself, even for its own mailbox
        yield ('send', foreign, 'foreign')            # the token of task 1 of another kernel
        yield ('give', me, pal)
        yield ('send', pal, (ear, me))
        yield ('recv',)
        yield ('give', ear, pal)
        yield ('send', pal, 'go on')
    last, _, k = outcome(boss)
    check([(r['task'], r['op']) for r in k.log if r['kind'] == 'denied'] == [(1, 'send'), (1, 'send'), (3, 'send')],
          "a self-made token, another kernel's token and a token not given are refused")
    check(heard == ['allowed'], 'after a give the token works')
    check(not any(isinstance(getattr(foreign, a), K.Kernel) for a in K.Capability.__slots__), 'a token does not hold the kernel')

    # the log is a hash chain that anyone holding the records can recompute
    def chain(log):
        h = hashlib.sha256(b'covenant-kernel-v1').hexdigest()
        for r in log:
            body = json.dumps({x: y for x, y in r.items() if x != 'hash'}, sort_keys=True, separators=(',', ':'))
            h = hashlib.sha256((h + body).encode()).hexdigest()
        return h
    check(chain(k.log) == last == k.log[-1]['hash'], 'the last hash can be recomputed from the records')
    for i in range(len(k.log)):
        changed = [dict(r) for r in k.log]; changed[i]['epoch'] += 1
        check(chain(changed) != last, 'a changed record changes the last hash')
    def says(text):
        def task(me): yield ('send', me, text)
        return task
    check(outcome(says('a'))[0] == outcome(says('b'))[0], 'the log does not show what was sent (a stated limit)')
    def faulty(me):
        yield ('yield',)
        raise RuntimeError
    check(raises(RuntimeError, lambda: outcome(faulty)), 'an error in a task stops the run (a stated limit)')
    check(raises(TypeError, lambda: outcome(asks(('spawn', 5, 'five')))), 'so does an error in starting one (a stated limit)')
    return 'kernel'


def messaging_tests():
    import covenant_messenger as M, covenant_witness as W
    rng = random.Random(2)
    ids = [M.Identity(seed=bytes([i]) * 32) for i in range(7)]
    alice, bob = ids[0], ids[1]
    f = alice.seal(bob.pub, bob.dh_pub, 'meet at the north gate', seq=1, _eph_seed=b'a')
    check(bob.open(f) == 'meet at the north gate', 'recipient reads the message')
    check(ids[2].open(f) is None, 'a frame for someone else is not opened')
    thief = M.Identity(seed=bytes([9]) * 32); thief.pub = bob.pub          # says it is bob, without bob's key
    check(thief.open(f) is None, 'without the recipient key the text cannot be decrypted')
    for field, was in f.items():
        other = not was if isinstance(was, bool) else was + 1 if isinstance(was, int) else was[:-1] + ('1' if was[-1] == '0' else '0')
        check(bob.open({**f, field: other}) is None, f'altered {field} is rejected')
        check(bob.open({**f, field: None}) is None and bob.open({x: y for x, y in f.items() if x != field}) is None, f'missing {field} is rejected')
    check(bob.open({**f, 'note': 'x'}) is None, 'an added field is rejected')
    check('north gate' not in json.dumps(f), 'plaintext is not in the frame')
    check((f['from'], f['to'], f['urgent']) == (alice.pub, bob.pub, False), 'anyone can read who, to whom and how urgent (a stated limit)')
    signed = bob.sign({'type': 'ack'}); data = M.canon(signed)
    check(M.verify_sig(bob.pub, data, signed['sig']), 'a good signature verifies')
    for pub, sig in ((bob.pub.upper(), signed['sig']), (bob.pub, signed['sig'].upper()), (bob.pub, signed['sig'] + ' '), (alice.pub, signed['sig']), (bob.pub, None), (5, 5)):
        check(not M.verify_sig(pub, data, sig), 'another key, or another spelling of the same key or signature, does not')

    # Kind Delivery: honest status
    out = M.Outbox(); out.queued(f)
    check(out.state[f['id']] == M.QUEUED, 'starts queued')
    out.handed_to_relay(f['id']); check(out.state[f['id']] == M.CARRIED, 'carried after hand-over')
    forged = ids[2].sign({'type': 'ack', 'msg': f['id'], 'by': bob.pub})
    check(not out.on_ack(forged) and out.state[f['id']] == M.CARRIED, 'forged ack never shows delivered')
    check(not out.on_ack(ids[2].ack(f)), 'ack from a non-recipient is rejected')
    read = M.Inbox(read_receipts=True).receipt(bob, f)
    for bad in (read, {}, {'msg': []}, {**bob.ack(f), 'sig': 5}, {**bob.ack(f), 'msg': 'x'}):
        check(not out.on_ack(bad) and out.state[f['id']] == M.CARRIED, 'nothing but a good acknowledgement shows delivered')
    check(out.on_ack(bob.ack(f)) and out.state[f['id']] == M.DELIVERED, 'real ack shows delivered')
    out.on_expiry(f['id']); check(out.state[f['id']] == M.DELIVERED, 'delivered is final')
    g = alice.seal(bob.pub, bob.dh_pub, 'x', seq=2, _eph_seed=b'b'); out.queued(g); out.on_expiry(g['id'])
    check(out.state[g['id']] == M.EXPIRED and not (out.on_ack(forged)), 'expiry is reported honestly')
    check(out.on_ack(bob.ack(g)) and out.state[g['id']] == M.DELIVERED, 'an acknowledgement that comes late still counts')
    lost, kept = (alice.seal(bob.pub, bob.dh_pub, text, seq=3, _eph_seed=text.encode()) for text in ('lost', 'kept'))
    out.queued(lost); out.queued(kept)
    swapped = {**kept, 'id': lost['id']}                  # a relay throws one away and puts its id on the other
    check(bob.open(swapped) is None, "a frame that carries another message's id is rejected")
    check(out.on_ack(bob.ack(swapped)) and (out.state[lost['id']], out.state[kept['id']]) == (M.QUEUED, M.DELIVERED),
          'an acknowledgement names the message by its contents, not by the id it came with')
    # honest estimates
    table = json.load(open(os.path.join(HERE, '..', 'sim', 'relay_results.json')))['rows']
    check(M.honest_estimate(10, table) == {'median_min': 55, 'p90_min': 141, 'basis': 'simulated, not measured'}, 'estimates come from the record and say so')
    check(M.honest_estimate(11, table) is None and M.honest_estimate(500, table) is None, 'unknown for a number of devices that was not simulated')
    # quiet hours and urgency
    def mail(i, sender='a', urgent=False): return {'id': i, 'from': sender, 'urgent': urgent}
    night, morning, noon = 2 * 60, 7 * 60, 12 * 60
    box = M.Inbox(quiet=(22 * 60, 7 * 60), urgent_tokens=2, contacts=['a'])
    check(box.arrive(mail(1), noon) == 'notify' and box.arrive(mail(2), 23 * 60) == 'hold', 'quiet hours hold non-urgent')
    check([box.arrive(mail(3, urgent=True), night) for _ in range(5)] == ['notify'] + ['seen'] * 4 and box.tokens['a'] == 1, 'copies of one message count once and spend one token')
    r = [box.arrive(mail(i, urgent=True), night) for i in (4, 5, 6)]
    check(r == ['notify', 'hold', 'hold'], 'urgent overrides quiet hours only within the budget')
    check(box.tokens['a'] + box.spent['a'] == 2, 'urgent tokens conserved')
    r = [box.arrive(mail(100 + i, f'new key {i}', True), night) for i in range(200)]
    check(r == ['hold'] * 200, 'urgent messages from 200 new keys are all held')
    check(box.release(night) == [], 'nothing is released during quiet hours')
    check([m['id'] for m in box.release(morning)] == [2, 5, 6] + list(range(100, 300)) and box.release(noon) == [], 'after them the held messages are handed over in order, once')
    box.new_day(); check(box.tokens['a'] == 2 and box.arrive(mail(7, urgent=True), night) == 'notify', 'tokens return daily')
    check(not M.Inbox(quiet=(60, 120)).in_quiet(30) and M.Inbox(quiet=(60, 120)).in_quiet(90), 'same-day quiet window')
    box = M.Inbox(); box.arrive(f, night)
    check([bob.open(m) for m in box.release(morning)] == ['meet at the north gate'], 'a held message can be read in the morning')
    # consent
    check(M.Inbox().receipt(bob, f) is None, 'no read receipt is made unless the recipient has turned them on')
    check((read['msg'], read['by']) == (f['id'], bob.pub) and M.verify_sig(bob.pub, M.canon(read), read['sig']), 'when turned on, it is signed and names the message')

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
    def verdict(frames, mid): return W.assess(frames)['messages'][mid]['verdict']
    for seed in range(1, 21):
        m, frames, cs = run(seed); mid = m['id']
        rep = W.assess(frames)
        check(rep['messages'][mid] == {'verdict': 'verified', 'evidence': [], 'grants_shown': len(frames) - 1, 'acknowledged': False}
              and rep['ignored_frames'] == 0, 'honest run is verified, and no delivery claimed without an ack')
        sh = list(frames) * 2; rng.shuffle(sh)
        check(W.assess(sh)['report_hash'] == rep['report_hash'], 'order and duplicates do not change the report')
        claim = {'type': 'claim', 'claim': 'delivered', 'msg': mid}
        check(W.assess(frames + [claim])['claims'][0]['verdict'] == 'unverifiable', 'unbacked delivered claim is unverifiable')
        check(W.assess(frames + [claim, ids[5].ack(m)])['claims'][0]['verdict'] == 'verified', 'delivered claim verified by the recipient ack')
        check(W.assess(frames + [claim, ids[3].ack(m)])['claims'][0]['verdict'] == 'unverifiable', 'ack by someone else proves nothing')
        check(W.assess(frames + [ids[5].ack(m)])['report_hash'] != rep['report_hash'], 'another valid frame can change the hash')
        if len(frames) > 2:
            check(verdict(frames[1:], mid) == 'unverifiable', 'missing origin: unverifiable, not contradicted')
        # attacks: each must be CONTRADICTED, for its own reason, and stay so under any extra or missing honest frames
        g0 = next(x for x in frames if x['type'] == 'grant'); giver = ids[0]
        def grant(**kw): return giver.sign({'type': 'grant', 'msg': mid, 'giver': giver.pub, 'receiver': ids[6].pub, **{'k': 0, 'recv': 8, 'given': 0, 'y': 0, 't': 4, **kw}})
        attacks = {
            'double-spend': (grant(), ['signed 2 different grants numbered 0']),
            'gives last copy': (grant(k=99, given=7, t=1), ['grant 99 does not keep one copy', 'grant 99 passes the midpoint']),
            'passes midpoint': (grant(k=98, given=4, y=2, t=2), ['grant 98 passes the midpoint']),
            'gives less than the rule': (grant(k=98, given=4, t=1), ['grant 98 gives 1 where the rule gives 2']),
            'inflated budget': (grant(k=97, recv=20, given=4, t=8), ['grant 97 claims to hold 16 copies of a budget of 8']),
            'reused copies': (grant(k=1000), ['grants 0 and 1000 reuse copies']),
            'impossible counts': (grant(k=96, given=4, y=-1, t=2), ['grant 96 has impossible counts']),
        }
        for name, (bad, why) in attacks.items():
            alone = W.assess([m, g0, bad])['messages'][mid]
            check(alone['verdict'] == 'contradicted' and alone['evidence'] == [f'{giver.pub[:8]} {w}' for w in why], f'{name} is contradicted, for that reason')
            check(verdict(frames + [bad], mid) == 'contradicted', f'{name} is contradicted')
            for _ in range(3):
                extra = [x for x in frames if rng.random() < 0.5]
                check(verdict([m, g0, bad] + extra, mid) == 'contradicted', f'{name} stays contradicted with other evidence')
        clash = [grant(k=5), grant(k=5, given=4, t=2), grant(k=6, given=4, t=2)]          # what 6 conflicts with depends on which 5
        check(len({W.assess(x)['report_hash'] for x in itertools.permutations([m] + clash)}) == 1, 'the order of conflicting frames does not matter either')
        # no choice of frames that shows a contradiction can be talked out of it by showing more
        pool = frames + [bad for bad, _ in attacks.values()]
        for _ in range(40):
            more = [x for x in pool if rng.random() < 0.6]; less = [x for x in more if rng.random() < 0.6]
            before, after = (W.assess(x)['messages'].get(mid, {}).get('verdict') for x in (less, more))
            check(before != 'contradicted' or after == 'contradicted', 'more frames never take back a contradiction')
            if after == 'verified':
                held = {m['from']: m['copies']}
                for x in more[1:]: held[x['giver']] = held.get(x['giver'], 0) - x['t']; held[x['receiver']] = held.get(x['receiver'], 0) + x['t']
                check(min(held.values()) >= 1 and sum(held.values()) == 8, 'verified: the grants shown add up, and every holder keeps a copy')
        # frames that prove nothing change neither the verdicts nor the hash, whoever sends them
        forged = {**g0, 't': g0['t'] + 1}
        junk = [forged, {**g0, 'sig': g0['sig'].upper()}, giver.sign({**g0, 'giver': giver.pub.upper(), 'receiver': ids[6].pub}), {'type': 'gossip'}, {}, 5, None, 'text']
        rep2 = W.assess(frames + junk + [claim])
        check(rep2['ignored_frames'] == len(junk) and rep2['messages'][mid]['verdict'] == 'verified', 'a frame with a bad signature proves nothing')
        check(rep2['report_hash'] == rep['report_hash'], 'same valid frames, same hash, whatever else an observer was sent')
        for x, fields in ((g0, ('msg', 'giver', 'receiver', 'k', 'recv', 'given', 'y', 't')), (m, ('from', 'to', 'copies'))):
            for field in fields:
                for wrong in ('8' if isinstance(x[field], int) else 8, None, True, [1]):
                    odd = W.assess(frames[2:] + [ids[0].sign({a: b for a, b in {**x, field: wrong}.items() if a not in ('sig', 'id')})])
                    check(odd['ignored_frames'] == 1, 'a signed frame with a field of the wrong kind is ignored')
    twin = W.assess([m, g0, {**g0, 'sig': 'another good signature'}], verify=lambda *a: True)['messages'][mid]
    check(twin['verdict'] == 'verified' and twin['grants_shown'] == 1, 'one grant signed twice is one grant')
    # stated limits of the witness
    lie = ids[1].sign({'type': 'grant', 'msg': mid, 'giver': ids[1].pub, 'receiver': ids[6].pub, 'k': 0, 'recv': 8, 'given': 0, 'y': 0, 't': 4})
    first = ids[0].sign({'type': 'grant', 'msg': mid, 'giver': ids[0].pub, 'receiver': ids[1].pub, 'k': 0, 'recv': 8, 'given': 0, 'y': 0, 't': 4})
    r = W.assess([m, first, lie])['messages'][mid]
    check((r['verdict'], r['evidence']) == ('unverifiable', []), 'a relay that overstates what it received is only unverifiable (a stated limit)')
    stranger = ids[6].sign({'type': 'grant', 'msg': mid, 'giver': ids[6].pub, 'receiver': ids[5].pub, 'k': 0, 'recv': 20, 'given': 0, 'y': 0, 't': 10})
    r = W.assess(frames + [stranger])['messages'][mid]
    check(r['verdict'] == 'contradicted' and all(e.startswith(ids[6].pub[:8]) for e in r['evidence']), 'any key can contradict any message, and is named in the evidence (a stated limit)')
    big = ids[0].sign({'type': 'msg', 'from': ids[0].pub, 'to': ids[1].pub, 'seq': 9, 'copies': 64, 'urgent': False, 'expiry_min': 1, 'eph': '', 'nonce': '', 'ct': ''})
    check(list(W.assess([big])['messages'].values())[0]['verdict'] == 'contradicted', 'origin budget above the cap is contradicted')
    lines = [json.dumps(x).encode() for x in frames] + [b'', b'not json', b'\xff\xfe', b'[' * 100000]
    p = subprocess.run([sys.executable, os.path.join(HERE, 'covenant_witness.py')], input=b'\n'.join(lines), stdout=subprocess.PIPE)
    shown = json.loads(p.stdout.decode())
    check(shown['report_hash'] == rep['report_hash'] and shown['ignored_frames'] == 3, 'the command line gives the same report, and broken lines do not stop it')

    # everything together on the kernel: alice -> relay -> bob; the tasks hand the frames they make to the witness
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
