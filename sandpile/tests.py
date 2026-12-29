#!/usr/bin/env python3
"""Random and exhaustive tests of mirror.py against the theorems of Part X.

    python3 tests.py            run everything (about a minute)
    python3 tests.py --quick    skip the exhaustive count on the 3 x 3 grid
    python3 tests.py --break    break one rule at a time; the named test must then fail

Every check is labelled with the Lean theorem or definition it tests. One check goes beyond the
Lean files: the number of recurrent piles is compared with the determinant of the grid Laplacian.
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

# --- random piles, runs and numbers -------------------------------------------------------------

def random_pile(N, top):
    return {v: rng.randint(0, top) for v in m.all_sites(N)}

def random_run(N, z, most=10 ** 5):
    """A random legal run: it stops when the pile has settled or after `most` topples."""
    t = []
    while len(t) < most:
        hot = [v for v in m.all_sites(N) if z.get(v, 0) >= m.NEED]
        if not hot:
            return t
        v = rng.choice(hot)
        z = m.topple(N, *v, z)
        t.append(v)
    return t

def another_order(N, z, t):
    """The topples of the legal run `t` in another legal order, chosen at random."""
    left, s = m.count_site(t), []
    while len(s) < len(t):
        v = rng.choice([v for v in left if left[v] > 0 and z.get(v, 0) >= m.NEED])
        left[v] -= 1
        z = m.topple(N, *v, z)
        s.append(v)
    return s

def forced_until_settled(N, z, t):
    """`t`, and then forced topples until every cell has fewer than four grains."""
    y = m.force_run(N, t, z)
    t = list(t)
    while True:
        hot = [v for v in m.all_sites(N) if y.get(v, 0) >= 4]
        if not hot:
            return t
        v = rng.choice(hot)
        y = m.force_topple(N, *v, y)
        t.append(v)

# --- Sandpile.lean ------------------------------------------------------------------------------

def test_runs():
    """Any legal run, settled or not: the three ledgers and the bounds that follow."""
    for N in range(1, 9):
        for (r, c) in m.all_sites(N):
            ok(sorted(v for v in m.all_sites(N) if m.next_to(r, c, *v))
               == sorted(v for v in m.neighbours(r, c) if m.on_grid(N, *v)), "Next")
    for N in range(1, 25):
        w = {v: m.weight(N, *v) for v in m.all_sites(N)}
        for v in w:
            ok(4 * w[v] == m.nbr_sum(w, *v) + 4 + m.edge_drop(N, *v), "weight_eq")
            ok(2 * w[v] <= (N + 1) ** 2, "weight_le")
            ok(m.nbr_sum(m.flat(N, 1), *v) + m.edge_grains_at(N, *v) == 4, "four_sides")
    for _ in range(2500):
        N = rng.randint(1, 7)
        z = random_pile(N, rng.choice([5, 12, 40]))
        t = random_run(N, z, rng.choice([1, 3, 10, 200]))
        out, n = m.run_topples(N, t, z), m.count_site(t)
        ok(m.legal(N, t, z), "Legal")
        ok(all(out[v] + 4 * n[v] == z[v] + m.nbr_sum(n, *v) for v in m.all_sites(N)), "run_ledger")
        ok(m.potential(N, out) + 4 * len(t) + m.sum_along(lambda r, c: m.edge_drop(N, r, c), t)
           == m.potential(N, z), "potential_ledger")
        ok(4 * len(t) <= m.potential(N, z), "length_le_potential")
        ok(8 * len(t) <= m.total_grains(N, z) * (N + 1) ** 2, "legal_run_length_le")
        ok(m.total_grains(N, out) + m.sum_along(lambda r, c: m.edge_grains_at(N, r, c), t)
           == m.total_grains(N, z), "grain_ledger")
        ok(max(out.values()) <= m.total_grains(N, z), "cell_le_start")

def test_order():
    """Order does not matter, and least action."""
    for _ in range(1500):
        N = rng.randint(1, 5)
        z = random_pile(N, 9)
        t = random_run(N, z, rng.choice([2, 6, 20]))
        s = another_order(N, z, t)
        ok(m.legal(N, s, z) and m.same(m.run_topples(N, s, z), m.run_topples(N, t, z)),
           "run_eq_of_count")
        # two runs to the end, the second one in its own random order
        s, t = random_run(N, z), random_run(N, z)
        ok(m.count_site(s) == m.count_site(t)
           and m.same(m.run_topples(N, s, z), m.run_topples(N, t, z)), "stabilization_unique")
        # a list of topples, most of them not legal and some off the grid, that settles the pile
        near = [(r, c) for r in range(N + 2) for c in range(N + 2)]
        f = forced_until_settled(N, z, [rng.choice(near) for _ in range(rng.randint(0, 12))])
        u, n = m.count_site(f), m.count_site(s)
        ok(all(z[v] + m.nbr_sum(u, *v) < 4 * u[v] + 4 for v in m.all_sites(N))
           and all(n[v] <= u[v] for v in n), "least_action")
        ok(all(x < 4 for x in m.force_run(N, f, z).values())
           and all(n[v] <= f.count(v) for v in n), "least_action_forced")

def test_program():
    """The program that settles, and adding grains."""
    for _ in range(1200):
        N = rng.randint(1, 6)
        z = random_pile(N, rng.choice([3, 6, 20]))
        t = m.settling_run(N, z)
        ok(m.legal(N, t, z) and m.is_stable(N, m.stabilize(N, z)), "stabilize_sound")
        ok(m.same(m.run_topples(N, random_run(N, z), z), m.stabilize(N, z)), "settles_to_stabilize")
        a, b = random_pile(N, 3), random_pile(N, 3)
        ok(m.legal(N, t, m.add(z, a))
           and m.same(m.run_topples(N, t, m.add(z, a)), m.add(m.run_topples(N, t, z), a)),
           "legal_add")
        za, zb = m.stabilize(N, m.add(z, a)), m.stabilize(N, m.add(z, b))
        ok(m.same(m.stabilize(N, m.add(m.stabilize(N, z), a)), za), "stabilize_add")
        ok(m.same(m.stabilize(N, m.add(za, b)), m.stabilize(N, m.add(zb, a))), "drops_comm")

# --- SandpileRecurrence.lean --------------------------------------------------------------------

def test_burning():
    """The burning test on random piles."""
    for N in range(1, 9):
        ok(m.burn_test(N, m.flat(N, 3)), "full_passes")
    for _ in range(1200):
        N = rng.randint(1, 5)
        # most random piles fail, so half of the piles come from the full pile
        z = random_pile(N, rng.choice([3, 3, 5]))
        if rng.random() < 0.5:
            z = m.stabilize(N, m.add(m.flat(N, 3), random_pile(N, 5)))
            ok(m.burn_test(N, z), "passes_add")
        n = m.count_site(random_run(N, m.add(z, m.edge_grains(N))))
        ok(m.burn_test(N, z) == all(n[v] == 1 for v in m.all_sites(N)), "passes_iff_once")
        if not m.is_stable(N, z):
            continue
        y = {v: rng.randint(z[v], 3) for v in z}
        ok(m.burn_test(N, y) or not m.burn_test(N, z), "passes_of_le")
        # one grain at a time, settling after each, or all at once
        w = random_pile(N, 1)
        drops = [v for v in w for _ in range(w[v])]
        rng.shuffle(drops)
        x = z
        for v in drops:
            x = m.stabilize(N, m.add(x, m.grain(*v)))
        ok(m.same(x, m.stabilize(N, m.add(z, w))), "chain_iff")
        # take topples back from a passing pile; what results settles there again
        if m.burn_test(N, z):
            k, e = rng.randint(1, 3), random_pile(N, 1)
            u = {v: k * m.weight(N, *v) + e[v] for v in z}
            b = {v: z[v] + 4 * u[v] - m.nbr_sum(u, *v) for v in z}
            if min(b.values()) >= 0:
                ok(m.same(m.stabilize(N, b), z), "settles_at_passing")

def reachable(N, start):
    """Everything the chain can reach from `start`: drop a grain on some cell, settle, repeat."""
    sites = m.all_sites(N)
    seen, todo = {start}, [start]
    while todo:
        cur = dict(zip(sites, todo.pop()))
        for v in sites:
            out = m.stabilize(N, m.add(cur, m.grain(*v)))
            t = tuple(out[s] for s in sites)
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return seen

def determinant(N):
    sites = m.all_sites(N)
    a = [[Fraction(4 if s == t else -1 if m.next_to(*s, *t) else 0) for t in sites] for s in sites]
    det = Fraction(1)
    for i in range(len(a)):
        p = next(k for k in range(i, len(a)) if a[k][i] != 0)
        if p != i:
            a[i], a[p] = a[p], a[i]
            det = -det
        det *= a[i][i]
        for k in range(i + 1, len(a)):
            f = a[k][i] / a[i][i]
            a[k] = [x - f * y for x, y in zip(a[k], a[i])]
    return int(det)

def test_dhar(sizes):
    """The burning theorem (Dhar 1990; Majumdar and Dhar 1992) on every stable pile of small grids.
    On the 1 x 1 and 2 x 2 grids both sides are computed as they are defined. On the 3 x 3 grid the
    chain is followed from the full pile only; by the theorem, what it reaches is what the chain can
    reach from every stable pile."""
    for N in sizes:
        sites = m.all_sites(N)
        piles = list(itertools.product(range(4), repeat=len(sites)))
        passing = {t for t in piles if m.burn_test(N, dict(zip(sites, t)))}
        if N <= 2:
            reach = {t: reachable(N, t) for t in piles}
            for t in piles:
                ok((t in passing) == all(t in reach[b] for b in reach[t]),
                   "burning_iff_recurrent, burnTest_iff")
                ok((t in passing) == all(t in reach[a] for a in piles),
                   "burning_iff_reached_from_all")
        else:
            ok(passing == reachable(N, (3,) * len(sites)), "burning_iff_reached_from_all")
        ok(len(passing) == determinant(N), "count = determinant (not a theorem here)")
        print(f"  {N} x {N}: {len(passing)} recurrent piles among {len(piles)} stable ones, "
              f"the determinant is {determinant(N)}")

# --- SandpileGraph.lean -------------------------------------------------------------------------

def test_graph():
    """Random directed graphs with random thresholds, chips below zero allowed."""
    for _ in range(1500):
        n = rng.randint(1, 5)
        give = [[rng.randint(0, 2) for _ in range(n)] for _ in range(n)]
        need = [sum(give[v][x] for x in range(n) if x != v) + rng.randint(1, 3) for v in range(n)]
        sites = range(n)
        t = [rng.randrange(n) for _ in range(rng.randint(0, 10))]
        z = [rng.randint(-3, 15) for _ in sites]
        s = t[:]
        rng.shuffle(s)
        ok(m.run(need, give, s, z) == m.run(need, give, t, z), "Graph.run_eq_of_count")
        def fire_until_stable(t, order):
            y, t = m.run(need, give, t, z), list(t)
            while any(y[v] >= need[v] for v in sites):
                v = order([v for v in sites if y[v] >= need[v]])
                y = m.fire(need, give, v, y)
                t.append(v)
            return t
        # `t` starts with firings that are mostly not legal and ends with every site stable
        t = fire_until_stable(t, rng.choice)
        s1, s2 = fire_until_stable([], min), fire_until_stable([], rng.choice)
        ok(m.graph_legal(need, give, s1, z) and all(s1.count(v) <= t.count(v) for v in sites),
           "Graph.least_action")
        ok(sorted(s1) == sorted(s2) and m.run(need, give, s1, z) == m.run(need, give, s2, z),
           "Graph.stabilization_unique")

# --- one rule broken at a time ------------------------------------------------------------------

def corner_loses_one(N, r, c):
    return min((r in (1, N)) + (c in (1, N)), 1)

def edge_grains_without_corners(N):
    return {v: min(m.edge_grains_at(N, *v), 1) for v in m.all_sites(N)}

def fire_down_to_zero(need, give, v, z):
    return [max(z[x] - need[v], 0) if x == v else z[x] + give[v][x] for x in range(len(z))]

BREAKS = [  # what is broken; the change to mirror.py; the tests to run; the check that must fail
    ("a cell that topples loses three grains", dict(LOSE=3), test_runs, "run_ledger"),
    ("a neighbour gains two grains", dict(GAIN=2), test_runs, "run_ledger"),
    ("a cell may topple with three grains", dict(NEED=3), test_runs, "run_ledger"),
    ("the weight of a cell looks at its row alone", dict(weight=lambda N, r, c: r * (N + 1 - r)),
     test_runs, "weight_eq"),
    ("a corner sends one grain over the edge, not two", dict(edge_grains_at=corner_loses_one),
     test_runs, "four_sides"),
    ("the program stops after three topples",
     dict(settling_run=lambda N, z: m.settle(N, 3, z)), test_program, "stabilize_sound"),
    ("the burning test adds one grain to a corner, not two",
     dict(edge_grains=edge_grains_without_corners), test_burning, "full_passes"),
    ("on a graph, chips stop at zero and a site owes none", dict(fire=fire_down_to_zero),
     test_graph, "Graph.run_eq_of_count"),
]

def break_rules():
    missed = 0
    for what, change, tests, label in BREAKS:
        kept = {k: getattr(m, k) for k in change}
        for k, f in change.items():
            setattr(m, k, f)
        try:
            tests()
            caught = None
        except AssertionError as e:
            caught = str(e)
        for k, f in kept.items():
            setattr(m, k, f)
        if caught == label:
            print(f"broken rule caught: {what}: {label} fails")
        else:
            print(f"FAIL: {what}: expected {label} to fail, got {caught}")
            missed += 1
    return missed

if __name__ == "__main__":
    if "--break" in sys.argv:
        sys.exit(1 if break_rules() else 0)
    for test in (test_runs, test_order, test_program, test_burning, test_graph):
        test()
    test_dhar([1, 2] if "--quick" in sys.argv else [1, 2, 3])
    print(f"{checks} checks passed")
