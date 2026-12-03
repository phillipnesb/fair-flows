#!/usr/bin/env python3
"""Randomised and exhaustive tests of the mirror against the theorems of Sandpile.lean.

    python3 tests.py            run everything (about a minute)
    python3 tests.py --quick    skip the exhaustive 3 x 3 comparison
    python3 tests.py --break    break the topple rule on purpose; the tests must then fail

The last block tests something the Lean file does NOT prove: that its burning test picks out
exactly the recurrent states in the usual sense (those reachable from the full grid by adding
grains and stabilising), and that their number is the determinant of the grid Laplacian.
"""
import itertools, random, sys
from fractions import Fraction
import mirror as m

rng = random.Random(20261203)
checks = 0

def ok(cond, what):
    global checks
    checks += 1
    if not cond:
        raise AssertionError(what)

def random_config(N, top):
    return {s: rng.randint(0, top) for s in m.all_sites(N)}

def run(topple):
    # single topple: exact potential drop, grains, commutation, additivity
    for _ in range(4000):
        N = rng.randint(1, 7)
        z = random_config(N, 12)
        legal = [s for s in m.all_sites(N) if z[s] >= 4]
        if not legal:
            continue
        r, c = rng.choice(legal)
        z1 = topple(N, r, c, z)
        ok(m.psiH(N, z) - m.psiH(N, z1) == 4 + m.boundary_excess(N, r, c),
           "single_topple_potential_drop: psi drops by exactly 4 + boundary excess")
        ok(m.total_grains(N, z1) + 4 == m.total_grains(N, z) + m.interior_degree(N, r, c),
           "topple_totalGrains_le: grains lost equal the missing neighbours")
        r2, c2 = rng.choice(legal)
        ok(topple(N, r, c, topple(N, r2, c2, z)) == topple(N, r2, c2, topple(N, r, c, z)),
           "topple_comm: two legal topples commute")
        w = random_config(N, 5)
        ok(topple(N, r, c, m.add(z, w)) == m.add(z1, w), "topple_add_left")
        ok(all(z1[s] <= topple(N, r, c, m.add(z, w))[s] for s in m.all_sites(N)), "topple_mono")
    # whole runs: the fuel is enough, the ledger is exact, the result is stable
    for _ in range(1500):
        N = rng.randint(1, 8)
        z = random_config(N, rng.choice([3, 6, 20, 60]))
        out, steps, loss, _ = m.stabilize(N, z, topple)
        ok(m.is_stable(N, out), "stabilize_sound: the result is stable")
        ok(4 * steps <= m.psiH(N, z), "cert01: S <= psiH / 4")
        ok(m.psiH(N, out) + 4 * steps + loss == m.psiH(N, z), "cert01: the potential ledger is exact")
        ok(m.total_grains(N, out) <= m.total_grains(N, z), "stepStar_totalGrains_le")
        ok(max(out.values()) <= m.total_grains(N, z), "cert02: no cell exceeds the starting total")
    # the pile settles one way: random orders, same end, same topple counts; least action
    def random_run(N, z, stop=None):
        z, counts, n = dict(z), {}, 0
        while stop is None or n < stop:
            hot = [s for s in m.all_sites(N) if z[s] >= 4]
            if not hot:
                break
            r, c = rng.choice(hot)
            z = topple(N, r, c, z)
            counts[(r, c)] = counts.get((r, c), 0) + 1
            n += 1
        return z, counts
    for _ in range(1500):
        N = rng.randint(1, 5)
        z = random_config(N, 9)
        e1, k1 = random_run(N, z)
        e2, k2 = random_run(N, z)
        ok(e1 == e2 and k1 == k2,
           "stabilization_unique: two settling orders end in the same place with the same counts")
        ok(e1 == m.stabilize(N, z, topple)[0], "settles_to_stabilize: a settling run ends at stabilize")
        _, kp = random_run(N, z, stop=rng.randint(0, 6))
        ok(all(kp[s] <= k1.get(s, 0) for s in kp),
           "least_action: no legal run topples a cell more than a settling run")
    # the potential itself
    for N in range(1, 40):
        for r in range(0, N + 2):
            ok(4 * m.f1D(N, r) <= (N + 1) ** 2, "f1D_bound")
            for c in range(0, N + 2):
                ok(m.h(N, r, c) <= (N + 1) ** 2 // 2, "invariant1_potential_bound")
                if m.in_omega(N, r, c):
                    lap = 4 * m.h(N, r, c) - sum(m.h(N, i, j) for (i, j) in m.neighbours(r, c))
                    ok(lap == 4 + m.boundary_excess(N, r, c), "invariant2_laplacian_exact")
    # burning: toppling every cell once undoes the seed
    for _ in range(500):
        N = rng.randint(1, 6)
        z = random_config(N, 3)
        start = m.add(z, m.burn_seed(N))
        every = {s: start[s] + m.interior_degree(N, *s) - 4 for s in m.all_sites(N)}
        ok(every == z, "toppleAll_add_burnSeed")

def determinant(N):
    sites = m.all_sites(N)
    a = [[Fraction(4 if s == t else (-1 if t in m.neighbours(*s) else 0)) for t in sites] for s in sites]
    det = Fraction(1)
    for i in range(len(a)):
        p = next(k for k in range(i, len(a)) if a[k][i] != 0)
        if p != i:
            a[i], a[p] = a[p], a[i]; det = -det
        det *= a[i][i]
        for k in range(i + 1, len(a)):
            f = a[k][i] / a[i][i]
            a[k] = [x - f * y for x, y in zip(a[k], a[i])]
    return int(det)

def recurrent_by_reachability(N):
    """The usual definition, computed without the burning test: everything reachable from the
    full grid (all 3s) by adding one grain anywhere and stabilising."""
    sites = m.all_sites(N)
    start = tuple(3 for _ in sites)
    seen, todo = {start}, [start]
    while todo:
        cur = todo.pop()
        for k in range(len(sites)):
            z = dict(zip(sites, cur)); z[sites[k]] += 1
            out = m.stabilize(N, z)[0]
            t = tuple(out[s] for s in sites)
            if t not in seen:
                seen.add(t); todo.append(t)
    return seen

def recurrence(sizes):
    for N in sizes:
        sites = m.all_sites(N)
        burning = {t for t in itertools.product(range(4), repeat=len(sites))
                   if m.passes_burning(N, dict(zip(sites, t)))}
        reach = recurrent_by_reachability(N)
        ok(burning == reach, f"N={N}: burning test and reachability pick the same states")
        ok(len(burning) == determinant(N), f"N={N}: their number is det of the Laplacian")
        print(f"  N={N}: {len(burning)} recurrent states of {4 ** len(sites)} stable ones; "
              f"burning = reachability; det = {determinant(N)}")

if __name__ == "__main__":
    if "--break" in sys.argv:
        try:
            run(lambda N, r, c, z: m.topple(N, r, c, z, lose=3))
        except AssertionError as e:
            print("broken rule caught:", e)
            sys.exit(0)
        print("FAIL: a broken topple rule passed the tests")
        sys.exit(1)
    run(m.topple)
    recurrence([1, 2] if "--quick" in sys.argv else [1, 2, 3])
    print(f"{checks} checks passed")
