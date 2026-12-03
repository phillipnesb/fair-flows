#!/usr/bin/env python3
"""A Python mirror of the definitions in Sandpile.lean (Part X of the library).

Each function copies the Lean definition of the same name. A configuration is a dict from
(r, c) to a count; cells outside the grid {1..N} x {1..N} read as 0, as `ValidConfig` requires.
"""

def in_omega(N, r, c):
    return 1 <= r <= N and 1 <= c <= N

def f1D(N, x):
    return x * (N + 1 - x) if 1 <= x <= N else 0

def h(N, r, c):
    return f1D(N, r) + f1D(N, c) if in_omega(N, r, c) else 0

def boundary_excess(N, r, c):
    return ((f1D(N, c) if r == 1 else 0) + (f1D(N, c) if r == N else 0)
            + (f1D(N, r) if c == 1 else 0) + (f1D(N, r) if c == N else 0))

def neighbours(r, c):
    return [(r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)]

def interior_degree(N, r, c):
    return sum(1 for (i, j) in neighbours(r, c) if in_omega(N, i, j))

def boundary_degree(N, r, c):
    return 4 - interior_degree(N, r, c)

def all_sites(N):
    return [(r, c) for r in range(1, N + 1) for c in range(1, N + 1)]

def topple(N, r, c, z, lose=4):
    """`topple`: the cell loses four (truncated at 0), each neighbour in the grid gains one."""
    out = dict(z)
    out[(r, c)] = max(z.get((r, c), 0) - lose, 0)
    for (i, j) in neighbours(r, c):
        if in_omega(N, i, j):
            out[(i, j)] = z.get((i, j), 0) + 1
    return out

def psiH(N, z):
    return sum(h(N, r, c) * z.get((r, c), 0) for (r, c) in all_sites(N))

def total_grains(N, z):
    return sum(z.get(s, 0) for s in all_sites(N))

def is_stable(N, z):
    return all(z.get(s, 0) < 4 for s in all_sites(N))

def find_unstable_site(N, z):
    for s in all_sites(N):
        if z.get(s, 0) >= 4:
            return s
    return None

def stabilize(N, z, topple_fn=topple):
    """`stabilize`: fuel psiH / 4, as in Lean. Returns (final, topples, boundary loss, fuel left)."""
    fuel = psiH(N, z) // 4
    steps = loss = 0
    while fuel > 0:
        s = find_unstable_site(N, z)
        if s is None:
            break
        z = topple_fn(N, s[0], s[1], z)
        loss += boundary_excess(N, *s)
        steps += 1
        fuel -= 1
    return z, steps, loss, fuel

def burn_seed(N):
    return {s: boundary_degree(N, *s) for s in all_sites(N)}

def add(z1, z2):
    return {k: z1.get(k, 0) + z2.get(k, 0) for k in set(z1) | set(z2)}

def collect_burn_wave(N, fuel, z):
    script = []
    while fuel > 0:
        wave = [s for s in all_sites(N) if z.get(s, 0) >= 4]
        if not wave:
            break
        for s in wave:
            z = topple(N, s[0], s[1], z)
        script += wave
        fuel -= 1
    return script

def run_verified_burn_script(N, script, z):
    for (r, c) in script:
        if not (in_omega(N, r, c) and z.get((r, c), 0) >= 4):
            return None
        z = topple(N, r, c, z)
    return z

def passes_burning(N, z):
    """`findDharBurningScript` returns a script: the executable form of the burning test."""
    start = add(z, burn_seed(N))
    script = collect_burn_wave(N, N * N, start)
    if len(script) != N * N:
        return False
    out = run_verified_burn_script(N, script, start)
    return out is not None and all(out.get(s, 0) == z.get(s, 0) for s in all_sites(N))
