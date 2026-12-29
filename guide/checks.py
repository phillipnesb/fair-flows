#!/usr/bin/env python3
"""Recompute the numbers and exercise answers of the companion guide, and look up every Lean name it
cites in the list of the library's declarations (report/build/decls.jsonl). Historical remarks and
the case count of the C tests are not checked here."""
import json, math, os, re, sys, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..')
sys.path.insert(0, os.path.join(ROOT, 'report'))
from mirror import sweep, hg, guarded_shift, S, Q, E
ok = 0
def check(cond, what):
    global ok
    if not cond: raise SystemExit(f'FAILED: {what}')
    ok += 1

L3 = [0, 1, 2]; f0 = {0: 40, 1: 12, 2: 20}
check((S(L3, f0), Q(L3, f0), E(L3, f0)) == (72, 2144, 416), 'running S, Q, E')
check(Fr(72 * 72, 3) == 1728, 'S^2/n exact')
var = Fr(Q(L3, f0), 3) - Fr(72, 3) ** 2
check(var == Fr(416, 3) and abs(float(var) - 138.7) < 0.05, 'variance 416/3')
# E - nVar in [0,1)
rng = random.Random(1)
for _ in range(2000):
    n = rng.randrange(1, 9); f = {i: rng.randrange(0, 50) for i in range(n)}; L = list(range(n))
    nvar = Fr(Q(L, f)) - Fr(S(L, f) ** 2, n)
    check(0 <= E(L, f) - nvar < 1, 'E - nVar in [0,1)')
    check((E(L, f) == 0) == (len(set(f.values())) == 1), 'E = 0 iff equal')
# 3.1, 3.2
h = {0: 4, 1: 0, 2: 0}
check(E(L3, h) == 11 and Fr(16) - Fr(16, 3) == Fr(32, 3) and E(L3, h) - Fr(32, 3) == Fr(1, 3), 'ex 3.1')
check(E([0, 1], {0: 1, 1: 0}) == 1, 'ex 3.2')
# section 4: who holds the larger value depends on the order; the floor; the loss of a shocked move
def settle(c, pairs, f):
    while sweep(c, pairs, f) != f: f = sweep(c, pairs, f)
    return [f[i] for i in sorted(f)]
two = {0: 2, 1: 0, 2: 0}; rest = [(1, 0), (2, 0), (1, 2), (2, 1)]
check(settle(0, [(0, 1), (0, 2)] + rest, two) == [1, 1, 0], 'one order ends at (1,1,0)')
check(settle(0, [(0, 2), (0, 1)] + rest, two) == [1, 0, 1], 'another order ends at (1,0,1)')
check(settle(5, [(0, 1), (1, 0)], {0: 3, 1: 0}) == [3, 0], 'floor 5: (3, 0) is settled')
def shocks(c, reserve, f, es):          # each shock hits agent 1 after a move from 0 to 1
    for e in es:
        f = guarded_shift(c, f, 0, 1); used = min(reserve, e); reserve -= used
        f[1] = max(c, f[1] - (e - used))
    return f
check(sum(shocks(0, 4, {0: 40, 1: 40}, [4, 4]).values()) == 76, 'a reserve of 4, two shocks of 4: 4 lost')
check(sum(shocks(10, 0, {0: 12, 1: 12}, [5]).values()) == 22, 'a loss stops at the floor')
# 4.1
g = {0: 9, 1: 0, 2: 0}
a = sweep(0, [(0, 1), (1, 2)], g); b = sweep(0, [(1, 2), (0, 1)], g)
check([a[i] for i in L3] == [5, 2, 2] and [b[i] for i in L3] == [5, 4, 0], 'ex 4.1 states')
check(Q(L3, a) == 33 and Q(L3, b) == 41 and S(L3, a) == S(L3, b) == 9, 'ex 4.1 Q, S')
# 4.3: ceil rule oscillates on a two-way pair
f = [1, 0]; seen = []
for _ in range(6):
    for (u, v) in [(0, 1), (1, 0)]:
        if f[u] > f[v]:
            t = -(-(f[u] - f[v]) // 2); f[u] -= t; f[v] += t
    seen.append(tuple(f))
check(len(set(seen)) == 1 and seen[0] != (1, 1) and sum(seen[0]) == 1, 'ex 4.3 never settles')
f = [1, 0]; states = set()
for step in range(20):
    u, v = (0, 1) if step % 2 == 0 else (1, 0)
    if f[u] > f[v]:
        t = -(-(f[u] - f[v]) // 2); f[u] -= t; f[v] += t
    states.add(tuple(f))
check(states == {(0, 1), (1, 0)}, 'ex 4.3 oscillation between (1,0) and (0,1)')
# 4.4
check(416 // 2 == 208, 'ex 4.4 bound')
prod = 0; f = dict(f0)
for (u, v) in [(0, 1), (2, 1)]:
    t = min(max(f[u] - 10, 0), hg(f[u], f[v]))
    if t: prod += 1; f[u] -= t; f[v] += t
check(prod == 1 and [f[i] for i in L3] == [26, 26, 20], 'ex 4.4 actual')
# 5.x
check((12 - 40) % 256 == 228 and format(228, '08b') == '11100100', 'ex 5.1')
y, x = 2 ** 64 - 1, 5
check(((y + 2) % 2 ** 64 <= x) is True and (2 <= x and y <= (x - 2) % 2 ** 64) is False and not (y + 2 <= x), 'ex 5.2')
check(28 >> 1 == 14 and 28 & 1 == 0 and format(28, '08b') == '00011100' and format(14, '08b') == '00001110', 'ex 5.3')
check(200 + 100 == 300 and 300 % 256 == 44 and 200 % 256 > 300 % 256, 'wrap examples')
# 6.x
check(2 * 14 * (40 - 12 - 14) == 392 and 26 ** 2 + 26 ** 2 + 392 == 1744 == 40 ** 2 + 12 ** 2, 'ex 6.1')
t = hg(41, 12)
check(t == 14 and 2 * t * (29 - t) == 420 == 2 * t * t + 2 * t * (29 % 2) and 2 * t * (29 % 2) == 28, 'ex 6.2')
star = [(0, i) for i in range(1, 7)] + [(i, 0) for i in range(1, 7)]
st = {0: 11, 1: 10, 2: 12, 3: 10, 4: 12, 5: 11, 6: 10}
check(all(st[u] <= st[v] + 1 for u, v in star) and max(st.values()) - min(st.values()) == 2, 'ex 6.3 star state')
check(sweep(0, star, st) == st, 'ex 6.3 star state is a fixed point')
check([max(9 - 5 * r, 0) for r in range(3)] == [9, 4, 0] and [max(4 - 5 * r, 0) for r in range(2)] == [4, 0], 'ex 6.4, F7 example')
def cost(b, N):                         # digits times symbols for N different numbers
    d = 1
    while b ** d < N: d += 1
    return b * d
check((cost(2, 65536), cost(3, 65536)) == (32, 33), 'F10: 65,536 numbers cost 32 and 33')
check(all(cost(3, N) <= cost(b, N) for N in [65537, 3 ** 11, 3 ** 11 + 1, 2 ** 18, 4 ** 9 + 1, 2 ** 64]
          for b in range(2, 40)), 'F10: base 3 is not dearer above 65,536')
check(2 ** 19 < 10 ** 6 <= 2 ** 20 and abs(2 ** -16 - 1.53e-5) < 1e-7, 'ex 6.5')
check(1000 <= 2 ** 10 and 32 + 10 == 42, 'F8 example')
digits = {b: next(d for d in range(1, 200) if b ** d >= 2 ** 64) for b in (2, 3, 4, 10)}
check(digits == {2: 64, 3: 41, 4: 32, 10: 20} and 3 ** 40 < 2 ** 64 <= 3 ** 41, 'ex 6.6 digits')
check({b: b * d for b, d in digits.items()} == {2: 128, 3: 123, 4: 128, 10: 200}, 'F10 costs')
check(all((math.log(b) - 1) * s > 0 for b, s in [(2.0, -1), (2.7, -1), (2.75, 1), (3.0, 1)]), 'ex 6.6 derivative sign')
# staircase
path = [(i, i + 1) for i in range(5)] + [(i + 1, i) for i in range(5)]
stair = {i: 10 + i for i in range(6)}
check(sweep(10, path, stair) == stair and max(stair.values()) - min(stair.values()) == 5, 'staircase fixed, spread 5')
# ring spectral gap ~ 4 pi^2 / n^2
for n in (64, 256, 1024):
    lam = 2 - 2 * math.cos(2 * math.pi / n)
    check(abs(lam * n * n / (4 * math.pi ** 2) - 1) < 0.01, 'ring gap ~ 1/n^2')
# simulation facts quoted in the guide
r = json.load(open(os.path.join(ROOT, 'sim', 'results.json')))
s1 = r['s1']
tr = [x['traf'] / (x['E0'] / 2) for x in s1]
check(round(100 * min(tr), 1) == 98.8 and round(100 * max(tr), 1) == 99.8, 'F3 tightness 98.8-99.8%')
vol = [x['vol'] / (x['E0'] / 2) for x in s1]
check((round(100 * min(vol), 1), round(100 * max(vol), 1)) == (0.6, 2.2), 'volume 0.6-2.2%')
full = [x for x in s1 if x['spread'] == x['D']]
check(len(full) == 118 and len(s1) == 300, '118 of 300')
check(sum(1 for x in full if x['top'] in ('complete', 'star')) == 110, '110 on complete networks and stars')
rg = [x['D'] - x['spread'] for x in s1 if x['top'] in ('ring', 'grid')]
check(len(rg) == 120 and sum(1 for d in rg if d <= 1) == 45 and max(rg) == 8, '45 of 120, furthest 8 below')
check(max(x['D'] for x in s1) == 32 and min(x['D'] for x in s1) == 1, 'diameters from 1 to 32')
s2 = r['s2']
check(max(x['ratio'] for x in s2 if x['mode'] == 'random') < 0.01 and max(x['ratio'] for x in s2 if x['mode'] == 'adversarial') < 0.06, 'F4 <1% random, <6% adversarial')
s8 = {(x['order'], x['top'], x['n']): x for x in r['s8']}
check(all(s8[('shuffled', 'complete', n)]['max_sweeps'] == 1 for n in (64, 128)), 'complete one sweep from 64')
ring = s8[('shuffled', 'ring', 128)]['mean_sweeps']
check(round(ring) == 445 and 128 * 127 == 16256 and round(256 * ring, -3) == 114000, 'ring 128: 445 sweeps, 114,000 pairs')
check(round(100 * r['s4']['8']['double'], 3) == 99.606 and round(100 * (1 - 2 ** -8), 3) == 99.609, 'checksum 99.606 vs 99.609')
if r['s3'] is not None:                         # S3 needs NumPy; skipped without it
    f32, f64 = r['s3']['float32'][-1][1], r['s3']['float64'][-1][1]
    check(abs(f32 - 4.2e-8) < 0.1e-8 and f64 < f32 / 1000, 'float32 drift 4.2e-8, float64 far less')
check(r['s1_violations'] == 0 and r['s2_violations'] == 0 and len(s1) + len(s2) == 380, '380 runs, 0 violations')
# the simulator's move agrees with the copy of the Lean definitions in report/mirror.py
sys.path.insert(0, os.path.join(ROOT, 'sim'))
import simulate
for _ in range(20000):
    n = rng.randrange(2, 6); c = rng.randrange(0, 5)
    f = {i: rng.randrange(0, 60) for i in range(n)}; u, v = rng.randrange(n), rng.randrange(n)
    lst = [f[i] for i in range(n)]; simulate.step(c, lst, u, v)
    g = guarded_shift(c, f, u, v)
    check(lst == [g[i] for i in range(n)], 'simulator step = reference')
# Lean names cited in the guide
decls = {json.loads(l)['name'] for l in open(os.path.join(ROOT, 'report', 'build', 'decls.jsonl'))}
text = ''.join(open(os.path.join(HERE, f)).read() for f in ('part1.tex', 'part2.tex', 'part3.tex'))
names = {n.replace('\\_', '_') for n in re.findall(r'\\lean\{([^}]*)\}', text)}
skip = {'Nat', 'BitVec w', 'Classical.choice', 'propext', 'Quot.sound', 'sorry', 'decide'}
for n in sorted(names - skip):
    hits = [d for d in decls if d == 'CosmicCovenant.' + n or d.endswith('.' + n)]
    check(len(hits) >= 1, f'Lean name {n}')
print(f'{ok} checks passed; {len(names - skip)} Lean names resolved')
