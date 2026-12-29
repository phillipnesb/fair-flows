#!/usr/bin/env python3
"""Simulations for the primer "Fair Flows". Pure Python 3; NumPy is needed only for the
floating-point comparison (S3), which is skipped without it. Whole-number arithmetic copies the
Lean definitions (see report/mirror.py, whose worked examples Lean proves by `decide`).
S1 checks the proved formulas F1 to F5 at the end of each of its 300 runs, and S2 checks F4 on
each of its 80; a violation makes the script fail. S3, S4 and S8 only measure, and S5 to S7 only
tabulate formulas. All amounts start at or above the floor, so the floor never limits a move here.
The same seed writes the same sim/results.json (S3 also depends on NumPy)."""
import json, math, random, os, time
from collections import deque

SEED = 20261130
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json')

def hg(x, y): return (x - y) // 2 if y + 2 <= x else 0

def step(c, f, u, v):
    """Guarded shift; returns (t, dissipation)."""
    if u == v: return 0, 0
    x, y = f[u], f[v]
    t = min(max(x - c, 0), hg(x, y))
    if t:
        f[u] = x - t; f[v] = y + t
    return t, 2 * t * (x - y - t)

def Q(f): return sum(x * x for x in f)
def E(f): s = sum(f); return Q(f) - s * s // len(f)

# --- topologies (two-way schedules) ------------------------------------------------------------
def two_way(edges): return [(u, v) for (u, v) in edges] + [(v, u) for (u, v) in edges]
def complete(n): return [(u, v) for u in range(n) for v in range(n) if u != v]
def ring(n): return two_way([(i, (i + 1) % n) for i in range(n)])
def grid(n):
    s = int(round(math.sqrt(n))); assert s * s == n
    e = [(r * s + c, r * s + c + 1) for r in range(s) for c in range(s - 1)]
    e += [(r * s + c, (r + 1) * s + c) for r in range(s - 1) for c in range(s)]
    return two_way(e)
def star(n): return two_way([(0, i) for i in range(1, n)])
def random_graph(n, rng):
    while True:
        e = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < 3.0 / n]
        if diameter(n, two_way(e)) is not None: return two_way(e)

def diameter(n, pairs):
    adj = [[] for _ in range(n)]
    for u, v in pairs: adj[u].append(v)
    best = 0
    for s in range(n):
        d = [-1] * n; d[s] = 0; q = deque([s])
        while q:
            a = q.popleft()
            for b in adj[a]:
                if d[b] < 0: d[b] = d[a] + 1; q.append(b)
        if min(d) < 0: return None
        best = max(best, max(d))
    return best

# --- S1: sweeps to a fixed point; F1 to F5 checked on every run ----------------------------------
def s1(rng):
    rows, viol = [], 0
    tops = {'complete': complete, 'ring': ring, 'grid': grid, 'star': star, 'random': None}
    for name, mk in tops.items():
        for n in [16, 36, 64]:
            for trial in range(20):
                pairs = mk(n) if mk else random_graph(n, rng)
                rng.shuffle(pairs)                       # an arbitrary fixed schedule order
                D = diameter(n, pairs)
                c = 10
                f = [c + rng.randrange(0, 1001) for _ in range(n)]
                S0, Q0, E0 = sum(f), Q(f), E(f)
                sweeps = vol = traf = diss = prod = 0
                while True:
                    moved = False
                    for (u, v) in pairs:
                        t, d = step(c, f, u, v)
                        if t:
                            moved = True; prod += 1; vol += t; traf += t * t; diss += d
                    if not moved: break
                    sweeps += 1
                checks = [sum(f) == S0, min(f) >= c, E(f) + diss == E0, Q(f) + diss == Q0,
                          2 * vol <= 2 * traf <= E0, prod <= E0 // 2, sweeps <= E0 // 2,
                          all(f[u] <= f[v] + 1 for u, v in pairs), max(f) - min(f) <= D]
                viol += checks.count(False)
                rows.append(dict(top=name, n=n, D=D, E0=E0, sweeps=sweeps, prod=prod, vol=vol,
                                 traf=traf, spread=max(f) - min(f)))
    return rows, viol

# --- S2: any order: random single steps, and always the smallest move ("adversarial": a slow order,
# not proved to be the slowest); F4 checked on every run --------------------------------------------
def s2(rng):
    out, viol = [], 0
    for n in [8, 16]:
        for trial in range(20):
            pairs = complete(n); c = 0
            f0 = [rng.randrange(0, 201) for _ in range(n)]
            E0 = E(f0)
            for mode in ['random', 'adversarial']:
                f = list(f0); prod = 0
                while True:
                    live = [(u, v) for u, v in pairs if min(max(f[u] - c, 0), hg(f[u], f[v])) > 0]
                    if not live: break
                    if mode == 'random': u, v = rng.choice(live)
                    else: u, v = min(live, key=lambda p: (hg(f[p[0]], f[p[1]]), rng.random()))
                    step(c, f, u, v); prod += 1
                viol += 0 if prod <= E0 // 2 else 1
                out.append(dict(n=n, mode=mode, E0=E0, prod=prod, ratio=prod / max(1, E0 // 2)))
    return out, viol

# --- S3: rounding: floating-point averaging changes the total, whole-number sharing does not ------
def s3(rng):
    try:
        import numpy as np                       # only the floating-point comparison needs NumPy
    except ImportError:
        return None
    if os.environ.get('SIM_SKIP_FLOAT'):
        return None
    nrng = np.random.default_rng(SEED)
    n, rounds = 1000, 2000                       # 500 disjoint pairs per round = 1e6 pair-steps
    init = nrng.uniform(0, 1000, n)
    res = {}
    for name, dt in [('float32', np.float32), ('float64', np.float64)]:
        a = init.astype(dt); s0 = math.fsum(a.astype(np.float64)); pts = []
        for r in range(1, rounds + 1):
            p = nrng.permutation(n); i, j = p[: n // 2], p[n // 2:]
            m = ((a[i] + a[j]) / dt(2)).astype(dt); a[i] = m; a[j] = m
            if r in (1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000):
                pts.append((r * (n // 2), abs(math.fsum(a.astype(np.float64)) - s0) / s0))
        res[name] = pts
    # the guarded move on units of 1e-6, over a shorter schedule drawn the same way
    q = [int(round(x * 1e6)) for x in init]; s0 = sum(q); pts = []
    for r in range(1, 201):
        p = nrng.permutation(n)
        for u, v in zip(p[: n // 2], p[n // 2:]):
            if q[u] < q[v]: u, v = v, u
            step(0, q, u, v)
        if r in (1, 10, 100, 200): pts.append((r * (n // 2), abs(sum(q) - s0) / s0))
    res['integer'] = pts
    return res

# --- S4: checksum integrity ---------------------------------------------------------------------
def s4(rng):
    out = {}
    for w in [8, 16]:
        M = 1 << w; n = 64; T = 50000; det = {'single': 0, 'double': 0, 'conserving': 0}
        for _ in range(T):
            F = [rng.randrange(M) for _ in range(n)]; cs = sum(F) % M
            G = list(F); k = rng.randrange(n); G[k] = (G[k] + rng.randrange(1, M)) % M
            det['single'] += sum(G) % M != cs
            G = list(F); a, b = rng.sample(range(n), 2)
            G[a] = rng.randrange(M); G[b] = rng.randrange(M)
            if G != F: det['double'] += sum(G) % M != cs
            G = list(F); d = rng.randrange(1, M); G[a] = (G[a] + d) % M; G[b] = (G[b] - d) % M
            det['conserving'] += sum(G) % M != cs
        out[w] = {k: v / T for k, v in det.items()}
        out[w]['double_predicted'] = 1 - 1 / M
    return out

# --- S5: one move and one shock against a buffer that is full when it comes ----------------------
def s5():
    rows = []
    x, y, c = 40, 12, 10
    for gamma in [0, 2, 4, 6, 8]:
        losses = []
        for shock in range(0, 9):
            t = min(max(x - c, 0), hg(x, y))
            recip = max(c, y + t - max(shock - gamma, 0))
            losses.append((x + y) - ((x - t) + recip))
        rows.append(dict(gamma=gamma, losses=losses))
    return rows

# --- S6: minimal sanction -----------------------------------------------------------------------
def s6():
    B, S = 5, 4
    def gain(r, P): return (B + max(S - P, 0)) - (1 + r) * B   # deviate now vs care to the end
    return [dict(r=r, Pstar=max(S - r * B, 0), gains=[gain(r, P) for P in range(0, 7)]) for r in range(4)]

# --- S7: radix economy for the column theorems --------------------------------------------------
def s7():
    N = 2 ** 64
    rows = []
    for b in [2, 3, 4, 8, 10, 16]:
        d = 1
        while b ** d < N: d += 1
        rows.append(dict(base=b, digits=d, cost=b * d, b_over_ln_b=b / math.log(b)))
    return rows

# --- S8: convergence scaling (empirical, for conjectures) ----------------------------------------
def s8(rng):
    out = []
    for order in ['lexicographic', 'shuffled']:
        for name, mk in [('complete', complete), ('ring', ring)]:
            for n in [8, 16, 32, 64, 128]:
                ks = []
                for trial in range(10):
                    pairs = mk(n); c = 0
                    if order == 'shuffled': rng.shuffle(pairs)
                    f = [rng.randrange(0, 1001) for _ in range(n)]
                    k = 0
                    while True:
                        moved = False
                        for u, v in pairs:
                            if step(c, f, u, v)[0]: moved = True
                        if not moved: break
                        k += 1
                    ks.append(k)
                out.append(dict(order=order, top=name, n=n, mean_sweeps=sum(ks) / len(ks), max_sweeps=max(ks)))
    return out

if __name__ == '__main__':
    rng = random.Random(SEED); t0 = time.time()
    r1, v1 = s1(rng); r2, v2 = s2(rng)
    res = dict(seed=SEED, s1=r1, s1_violations=v1, s2=r2, s2_violations=v2, s3=s3(rng), s4=s4(rng),
               s5=s5(), s6=s6(), s7=s7(), s8=s8(rng))
    json.dump(res, open(OUT, 'w'), indent=1)
    print('S1 runs', len(r1), 'violations', v1, '| S2 runs', len(r2), 'violations', v2, '| time', round(time.time() - t0, 1), 's')
    if v1 or v2:
        raise SystemExit('a proved formula was violated in simulation')
