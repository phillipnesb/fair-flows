"""The Lean algorithms behind the report's examples, transcribed into Python.

`spec.py` and the guide compute some of their numbers with these functions, and Lean proves the
examples again (`by decide` in `CosmicCovenant/Representations/Examples.lean`). Agreement catches
slips in typing and transcription. It is no evidence that a definition is the right one: these
functions follow the Lean definitions line by line, so a mistake there would be a mistake here too.
"""

def hg(x, y):            # Abstract.halfGap
    return (x - y) // 2 if y + 2 <= x else 0

def tsubN(x, y):         # truncated subtraction ∸
    return x - y if y <= x else 0

def to_digits(b, n):     # Numerals.toDigits
    if n < b:
        return [n]
    return to_digits(b, n // b) + [n % b]

def of_digits(b, ds):    # Numerals.ofDigits
    v = 0
    for d in ds:
        v = v * b + d
    return v

def add_columns(b, n, c, xs, ys):
    if n == 0:
        return ([], c)
    s = (xs[0] if xs else 0) + (ys[0] if ys else 0) + c
    r = add_columns(b, n - 1, s // b, xs[1:], ys[1:])
    return ([s % b] + r[0], r[1])

def sub_columns(b, n, br, xs, ys):
    if n == 0:
        return ([], br)
    x = xs[0] if xs else 0
    y = ys[0] if ys else 0
    if y + br <= x:
        r = sub_columns(b, n - 1, 0, xs[1:], ys[1:])
        return ([x - y - br] + r[0], r[1])
    r = sub_columns(b, n - 1, 1, xs[1:], ys[1:])
    return ([x + b - y - br] + r[0], r[1])

def short_div(b, m, r, ds):
    if not ds:
        return ([], r)
    s = r * b + ds[0]
    p = short_div(b, m, s % m, ds[1:])
    return ([s // m] + p[0], p[1])

def col_add(b, xs, ys):
    n = max(len(xs), len(ys))
    z, c = add_columns(b, n, 0, xs[::-1], ys[::-1])
    return (z if c == 0 else z + [c])[::-1]

def col_tsub(b, xs, ys):
    n = max(len(xs), len(ys))
    z, br = sub_columns(b, n, 0, xs[::-1], ys[::-1])
    return z[::-1] if br == 0 else []

def col_lt(b, xs, ys):
    n = max(len(xs), len(ys))
    return sub_columns(b, n, 0, xs[::-1], ys[::-1])[1] == 1

def col_halve(b, xs):
    return short_div(b, 2, 0, xs)[0]

def col_min(b, xs, ys):
    return ys if col_lt(b, ys, xs) else xs

def col_halfgap(b, xs, ys):
    return col_halve(b, col_tsub(b, xs, ys))

def col_transfer(b, xs, ys, cs):
    return col_min(b, col_tsub(b, xs, cs), col_halfgap(b, xs, ys))

def shift_amount(c, f, u, v):
    return min(tsubN(f[u], c), hg(f[u], f[v]))

def guarded_shift(c, f, u, v):
    t = shift_amount(c, f, u, v)
    g = dict(f)
    if u == v:
        g[u] = f[u] - t
        return g
    g[u] = f[u] - t
    g[v] = f[v] + t
    return g

def sweep(c, pairs, f):
    for (u, v) in pairs:
        f = guarded_shift(c, f, u, v)
    return f

def S(L, f): return sum(f[i] for i in L)
def Q(L, f): return sum(f[i] * f[i] for i in L)
def E(L, f): return Q(L, f) - S(L, f) * S(L, f) // len(L)

def full_adder(x, y, c):
    return ((x ^ y) ^ c, (x & y) | (c & (x ^ y)))

def ripple(gate, n, c, xs, ys):
    if n == 0:
        return ([], c)
    s, c1 = gate(xs[0] if xs else 0, ys[0] if ys else 0, c)
    r = ripple(gate, n - 1, c1, xs[1:], ys[1:])
    return ([s] + r[0], r[1])
