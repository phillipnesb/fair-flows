#!/usr/bin/env python3
"""The definitions of Part X in Python: Sandpile.lean, SandpileRecurrence.lean, SandpileGraph.lean.

Each function copies the Lean definition of the same name (`runTopples` is `run_topples` here, and
`Next` is `next_to`). A pile is a dict from a cell (r, c) to a number of grains; a cell that is not
in the dict holds none. tests.py checks these copies against the theorems.

LOSE, GAIN and NEED are the three numbers of the topple rule. They stand here by name so that
tests.py can break the rule on purpose.
"""
from collections import Counter
from functools import lru_cache

LOSE = 4   # a cell that topples loses this many grains
GAIN = 1   # and each neighbour on the grid gains this many
NEED = 4   # a cell may topple when it holds at least this many

# --- the grid, a pile, a topple -----------------------------------------------------------------

def on_grid(N, r, c):
    return 1 <= r <= N and 1 <= c <= N

def next_to(r, c, i, j):
    return (i == r and (j + 1 == c or c + 1 == j)) or (j == c and (i + 1 == r or r + 1 == i))

@lru_cache(None)
def all_sites(N):
    return tuple((r, c) for r in range(1, N + 1) for c in range(1, N + 1))

def neighbours(i, j):
    return ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1))

def add(x, y):
    out = dict(x)
    for v, k in y.items():
        out[v] = out.get(v, 0) + k
    return out

def same(x, y):
    """Equality of piles: the same number of grains on every cell, on the grid and off it."""
    return all(x.get(v, 0) == y.get(v, 0) for v in x.keys() | y.keys())

def all_on_grid(N, z):
    return all(k == 0 or on_grid(N, *v) for v, k in z.items())

def is_stable(N, z):
    return all(z.get(v, 0) < NEED for v in all_sites(N))

def topple(N, r, c, z):
    """Whole numbers: `4 ≤ z r c` is not checked here, and the cell never falls below 0."""
    out = {v: z.get(v, 0) for v in all_sites(N)}     # nothing is kept off the grid
    if on_grid(N, r, c):
        out[(r, c)] = max(out[(r, c)] - LOSE, 0)
    for v in neighbours(r, c):
        if v in out:
            out[v] += GAIN
    return out

# --- runs ---------------------------------------------------------------------------------------

def run_topples(N, t, z):
    for (r, c) in t:
        z = topple(N, r, c, z)
    return z

def legal(N, t, z):
    for (r, c) in t:
        if not (on_grid(N, r, c) and z.get((r, c), 0) >= NEED):
            return False
        z = topple(N, r, c, z)
    return True

def count_site(t):
    """`countSite t` as a dict: how often each cell is listed."""
    return Counter(t)

def sum_along(g, t):
    return sum(g(r, c) for (r, c) in t)

def nbr_sum(u, i, j):
    return sum(u.get(v, 0) for v in neighbours(i, j))

def grain(r, c):
    return {(r, c): 1}

def total_grains(N, z):
    return sum(z.get(v, 0) for v in all_sites(N))

# --- weights and the edge -----------------------------------------------------------------------

def weight(N, r, c):
    return r * (N + 1 - r) + c * (N + 1 - c) if on_grid(N, r, c) else 0

def potential(N, z):
    return sum(weight(N, *v) * z.get(v, 0) for v in all_sites(N))

def edge_drop(N, r, c):
    return ((c * (N + 1 - c) if r == 1 else 0) + (c * (N + 1 - c) if r == N else 0)
            + (r * (N + 1 - r) if c == 1 else 0) + (r * (N + 1 - r) if c == N else 0))

def flat(N, k):
    return {v: k for v in all_sites(N)}

def edge_grains_at(N, r, c):
    return (r == 1) + (r == N) + (c == 1) + (c == N) if on_grid(N, r, c) else 0

def edge_grains(N):
    return {v: edge_grains_at(N, *v) for v in all_sites(N)}

# --- topples that are not legal -----------------------------------------------------------------

def force_topple(N, r, c, z):
    """Integers: a cell that topples without four grains owes some."""
    out = {v: z.get(v, 0) for v in all_sites(N)}
    if on_grid(N, r, c):
        out[(r, c)] -= LOSE
    for v in neighbours(r, c):
        if v in out:
            out[v] += GAIN
    return out

def force_run(N, t, z):
    for (r, c) in t:
        z = force_topple(N, r, c, z)
    return z

# --- the program that settles -------------------------------------------------------------------

def first_unstable(N, z):
    for v in all_sites(N):
        if z.get(v, 0) >= NEED:
            return v
    return None

def settle(N, k, z):
    t = []
    while k > 0:
        v = first_unstable(N, z)
        if v is None:
            break
        t.append(v)
        z = topple(N, *v, z)
        k -= 1
    return t

def settling_run(N, z):
    return settle(N, potential(N, z) // 4, z)

def stabilize(N, z):
    return run_topples(N, settling_run(N, z), z)

# --- the burning test ---------------------------------------------------------------------------

def burn_test(N, z):
    out = stabilize(N, add(z, edge_grains(N)))
    return all(out.get(v, 0) == z.get(v, 0) for v in all_sites(N))

# --- any graph (SandpileGraph.lean): need[v] chips to fire, give[v][x] of them go to site x -----

def fire(need, give, v, z):
    return [z[x] - need[v] if x == v else z[x] + give[v][x] for x in range(len(z))]

def run(need, give, t, z):
    for v in t:
        z = fire(need, give, v, z)
    return z

def graph_legal(need, give, t, z):
    for v in t:
        if z[v] < need[v]:
            return False
        z = fire(need, give, v, z)
    return True
