r"""The worked examples of the companion report and their Lean statements.

* `EXAMPLES`: each example has a Lean proposition, proved `by decide` in the generated
  `CosmicCovenant/Representations/Examples.lean`, and the decimal and binary lines printed in the
  report. Some values are computed here with `mirror.py`, others are typed; Lean checks every
  proposition. Lean does not see the printed lines, so a number typed into one is checked by reading.
* `NUMERALS`: every binary numeral printed with `B(...)`. Lean checks that its bits denote the number
  (`Tests/ReportNumerals.lean`).
"""
from mirror import *

NUMERALS = []          # (base, digits, value) — each becomes a Lean check

def D(n):                # a decimal numeral: Python's own, not checked in Lean
    return str(n)

def B(n, w=None):
    ds = to_digits(2, n)
    if w is not None:
        assert len(ds) <= w, (n, w)
        ds = [0] * (w - len(ds)) + ds
    NUMERALS.append((2, ds, n))
    s = ''.join(map(str, ds))
    # group in nibbles from the right
    groups = []
    while s:
        groups.insert(0, s[-4:]); s = s[:-4]
    return r'\texttt{' + r'\,'.join(groups) + '}'

def L(ds):               # a digit list as Lean source
    return '[' + ', '.join(map(str, ds)) + ']'

def LB(bits):            # a list of bits as a Lean `List Bool`
    return '[' + ', '.join('true' if b else 'false' for b in bits) + ']'

# ---------------------------------------------------------------------------------------------
# Running example: three agents, floor c = 10, schedule P = [(0,1), (2,1)].
POP = [0, 1, 2]
F0 = {0: 40, 1: 12, 2: 20}
C = 10
P = [(0, 1), (2, 1)]
F1 = sweep(C, P, F0)
assert [F1[i] for i in POP] == [26, 26, 20]
assert sweep(C, P, F1) == F1
assert (S(POP, F0), Q(POP, F0), E(POP, F0)) == (72, 2144, 416)
assert (S(POP, F1), Q(POP, F1), E(POP, F1)) == (72, 1752, 24)

LEAN_DEFS = r'''
/-- Agents of the running example. -/
def pop : List Nat := [0, 1, 2]

/-- Running example state `(40, 12, 20)`. -/
def F0 : Nat → Nat := fun i => if i = 0 then 40 else if i = 1 then 12 else 20

/-- Running example schedule: `0 → 1`, then `2 → 1`. -/
def sched : List (Nat × Nat) := [(0, 1), (2, 1)]

/-- The running example in 8-bit registers. -/
def R0 : Nat → BitVec 8 := fun i => BitVec.ofNat 8 (F0 i)

/-- A state whose register sum overflows 8 bits: `(250, 200, 40)`. -/
def G0 : Nat → BitVec 8 := fun i => if i = 0 then 250#8 else if i = 1 then 200#8 else 40#8

/-- Profile example: `(4, 0, 0)` on three agents. -/
def H0 : Nat → Nat := fun i => if i = 0 then 4 else 0

/-- Every ordered pair of distinct agents among three. -/
def complete3 : List (Nat × Nat) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- Integer example `(−7, 5, 0)`. -/
def I0 : Nat → Int := fun i => if i = 0 then -7 else if i = 1 then 5 else 0
'''

EXAMPLES = []

def ex(name, lean, rows, caption):
    EXAMPLES.append(dict(name=name, lean=lean, rows=rows, caption=caption))
    return name

# --- numerals -------------------------------------------------------------------------------
ex('numerals_2144',
   f'Numerals.toDigits 10 2144 = {L(to_digits(10, 2144))} ∧ Numerals.toDigits 2 2144 = {L(to_digits(2, 2144))}',
   [(f'{D(2144)} = 2\\cdot 10^3+1\\cdot10^2+4\\cdot 10+4',
     f'{B(2144)} = 2^{{11}}+2^{{6}}+2^{{5}}'),
    (f'4\\text{{ digits}},\\ {D(2144)} < 10^4', f'12\\text{{ bits}},\\ {D(2144)} < 2^{{12}} = {D(4096)}')],
   'The system energy of the running example, written in base 10 and base 2.')
last3, last8 = to_digits(10, 2144)[-3:], to_digits(2, 2144)[-8:]
assert of_digits(10, last3) == 144 == 2144 % 10 ** 3 and of_digits(2, last8) == 96 == 2144 % 2 ** 8
ex('numerals_mod',
   f'(Numerals.toDigits 10 2144).drop 1 = {L(last3)} ∧ Numerals.ofDigits 10 {L(last3)} = 2144 % 10 ^ 3 ∧ (Numerals.toDigits 2 2144).drop 4 = {L(last8)} ∧ Numerals.ofDigits 2 {L(last8)} = 2144 % 2 ^ 8',
   [(f'\\text{{last 3 digits of }}{D(2144)} = {D(144)} = {D(2144)} \\bmod 10^3',
     f'\\text{{low 8 bits of }}{B(2144)} = {B(96, 8)} = {D(2144)} \\bmod 2^8')],
   'The last $K$ digits of a number denote its remainder modulo $b^K$.')

# --- columns --------------------------------------------------------------------------------
a26 = to_digits(10, 26); b26 = to_digits(2, 26)
assert col_add(10, a26, a26) == to_digits(10, 52) and col_add(2, b26, b26) == to_digits(2, 52)
ex('columns_add',
   f'Columns.add 10 {L(a26)} {L(a26)} = {L(to_digits(10, 52))} ∧ Columns.add 2 {L(b26)} {L(b26)} = {L(to_digits(2, 52))}',
   [(f'{D(26)} + {D(26)}:\\ 6+6 = 12 \\to 2\\text{{ carry }}1;\\ 2+2+1=5;\\ = {D(52)}',
     f'{B(26)} + {B(26)} = {B(52)}\\ \\text{{(carries ripple left)}}')],
   'Column addition: the two agents at 26 hold 52 together.')
x40 = to_digits(10, 40); y12 = to_digits(10, 12); c10 = to_digits(10, 10)
bx40 = to_digits(2, 40); by12 = to_digits(2, 12); bc10 = to_digits(2, 10)
t_dec = col_tsub(10, x40, y12); t_bin = col_tsub(2, bx40, by12)
h_dec = col_halve(10, t_dec); h_bin = col_halve(2, t_bin)
tr_dec = col_transfer(10, x40, y12, c10); tr_bin = col_transfer(2, bx40, by12, bc10)
assert of_digits(10, t_dec) == 28 == of_digits(2, t_bin)
assert of_digits(10, h_dec) == 14 == of_digits(2, h_bin)
assert of_digits(10, tr_dec) == 14 == of_digits(2, tr_bin)
ex('columns_tsub',
   f'Columns.tsub 10 {L(x40)} {L(y12)} = {L(t_dec)} ∧ Columns.tsub 2 {L(bx40)} {L(by12)} = {L(t_bin)} ∧ Columns.tsub 10 {L(y12)} {L(x40)} = []',
   [(f'{D(40)} \\tsub {D(12)}:\\ 0<2 \\Rightarrow 10-2=8,\\ \\text{{borrow}};\\ 4-1-1 = 2;\\ = {D(28)}',
     f'{B(40)} \\tsub {B(12, 6)} = {B(28, 6)}'),
    (f'{D(12)} \\tsub {D(40)} = 0\\ \\text{{(borrow out)}}', r'\text{borrow out} \Rightarrow 0')],
   'Truncated subtraction by columns; a borrow out of the last column means the answer is 0.')
ex('columns_lt',
   f'Columns.lt 10 {L(y12)} {L(x40)} = true ∧ Columns.lt 2 {L(bx40)} {L(by12)} = false',
   [(f'{D(12)} < {D(40)}\\ \\text{{(borrow out of }}12-40\\text{{)}}',
     f'{B(40)} \\not< {B(12, 6)}\\ \\text{{(no borrow out of }}40-12\\text{{)}}')],
   'Comparison is read off the borrow flag.')
ex('columns_halve',
   f'Columns.halve 10 {L(t_dec)} = {L(h_dec)} ∧ Columns.halve 2 {L(t_bin)} = {L(h_bin)}',
   [(f'{D(28)}/2:\\ 2/2 = 1\\text{{ r }}0;\\ 8/2 = 4;\\ = {D(14)}',
     f'{B(28, 6)} \\shr 1 = {B(14, 6)}')],
   'Halving: short division by 2 in base 10, a one-place right shift in base 2.')
ex('columns_transfer',
   f'Columns.transfer 10 {L(x40)} {L(y12)} {L(c10)} = {L(tr_dec)} ∧ Columns.transfer 2 {L(bx40)} {L(by12)} {L(bc10)} = {L(tr_bin)}',
   [(f'\\min({D(40)}\\tsub{D(10)},\\ \\lfloor({D(40)}-{D(12)})/2\\rfloor) = \\min({D(30)},{D(14)}) = {D(14)}',
     f'\\min({B(30, 6)},\\ {B(14, 6)}) = {B(14, 6)}')],
   'The protocol transfer from the donor at 40 to the recipient at 12 above the floor 10.')
le12 = to_digits(10, 12)[::-1]; le40 = to_digits(10, 40)[::-1]
w10 = sub_columns(10, 2, 0, le12, le40)
le12b = (to_digits(2, 12)[::-1] + [0] * 8)[:8]; le40b = (to_digits(2, 40)[::-1] + [0] * 8)[:8]
w2 = sub_columns(2, 8, 0, le12b, le40b)
assert of_digits(10, w10[0][::-1]) == 72 and w10[1] == 1
assert of_digits(2, w2[0][::-1]) == 228 and w2[1] == 1
ex('columns_wrap',
   f'Columns.subColumns 10 2 0 {L(le12)} {L(le40)} = ({L(w10[0])}, 1) ∧ Columns.subColumns 2 8 0 {L(le12b)} {L(le40b)} = ({L(w2[0])}, 1)',
   [(f'{D(12)} - {D(40)} \\text{{ in 2 columns}} = {D(72)} = 10^2 - {D(28)}\\ \\text{{(ten\'s complement)}}',
     f'{B(12, 8)} - {B(40, 8)} = {B(228, 8)} = 2^8 - {D(28)}\\ \\text{{(two\'s complement)}}')],
   'Fixed-width subtraction wraps around: the borrow out is 1 and the digits hold the complement.')
sd = short_div(2, 2, 0, to_digits(2, 28))
assert sd == ([0, 1, 1, 1, 0], 0)
ex('columns_shortdiv_binary',
   f'Columns.shortDiv 2 2 0 {L(to_digits(2, 28))} = ({L(sd[0])}, 0)',
   [(f'{D(28)} = 2\\cdot{D(14)} + 0', f'{B(28)} \\to {B(14, 5)},\\ \\text{{remainder bit }}0')],
   'Short division by 2 in binary moves every bit one place right; the last bit is the remainder.')
assert full_adder(1, 1, 1) == (1, 1) and full_adder(1, 0, 1) == (0, 1)
le26 = to_digits(2, 26)[::-1]
assert ripple(full_adder, 5, 0, le26, le26) == ([0, 0, 1, 0, 1], 1)
LEAN_DEFS += f'''
/-- The bits of 26, units first. -/
def bits26 : List Bool := {LB(le26)}
'''
ex('full_adder',
   f'Columns.fullAdder true true true = (true, true) ∧ Columns.fullAdder true false true = (false, true) ∧ Columns.ripple Columns.fullAdder 5 false bits26 bits26 = ({LB([0, 0, 1, 0, 1])}, true)',
   [(r'1+1+1 = 3 = 1 + 2\cdot 1', r'\text{sum }1\oplus1\oplus1 = 1,\ \text{carry } 1'),
    (r'1+0+1 = 2 = 0 + 2\cdot 1', r'\text{sum }1\oplus0\oplus1 = 0,\ \text{carry } 1'),
    (f'{D(26)}+{D(26)} = {D(52)} = {D(20)} + 2^5', f'\\text{{five adders: }}{B(26)} + {B(26)} = {B(20)},\\ \\text{{carry }}1')],
   'A full adder adds one column of bits; a chain of five adds 26 and 26.')

# --- registers ------------------------------------------------------------------------------
ex('reg_halfgap',
   'Machine.halfGapBV (40#8) (12#8) = 14#8 ∧ Machine.tsub (40#8) (12#8) = 28#8 ∧ Machine.tsub (12#8) (40#8) = 0#8 ∧ Machine.halve (28#8) = 14#8',
   [(f'\\hg({D(40)},{D(12)}) = \\lfloor {D(28)}/2\\rfloor = {D(14)}',
     f'{B(28, 8)} \\shr 1 = {B(14, 8)}'),
    (f'{D(12)} \\tsub {D(40)} = 0', f'{B(40, 8)} \\not\\leu {B(12, 8)} \\Rightarrow {B(0, 8)}')],
   'The half gap and truncated subtraction in 8-bit registers.')
ex('reg_route',
   'Machine.routeAidBV (40#8) (12#8) (1#8) (10#8) (4#8) = 26#8 ∧ Machine.routeAidDonorBV (40#8) (12#8) (10#8) = 26#8 ∧ routeAidSpec (40 : UInt64) 12 1 10 4 = 26 ∧ routeAidDonorSpec (40 : UInt64) 12 10 = 26',
   [(f'\\text{{recipient}}\\ \\max({D(10)},\\ {D(12)}+{D(14)} \\tsub ({D(1)}\\tsub{D(4)})) = {D(26)}',
     f'{B(12, 8)} \\boxplus {B(14, 8)} = {B(26, 8)}'),
    (f'\\text{{donor}}\\ {D(40)} - {D(14)} = {D(26)}', f'{B(40, 8)} \\boxminus {B(14, 8)} = {B(26, 8)}')],
   'The two pair updates on the running pair: the register programs in 8 bits, and the specifications of the C functions in 64 bits.')
ex('reg_high',
   'Machine.routeAidBV (250#8) (240#8) (0#8) (10#8) (0#8) = 245#8 ∧ Machine.routeAidDonorBV (250#8) (240#8) (10#8) = 245#8',
   [(f'{D(250)}, {D(240)}:\\ t=\\min({D(240)},\\hg({D(250)},{D(240)}))={D(5)}',
     f'{B(240, 8)}\\boxplus{B(5, 8)} = {B(245, 8)} \\le 2^8-1')],
   'Near the top of the range the recipient still fits its register.')
ex('reg_wrap',
   '(12#8 - 40#8) = 228#8 ∧ (200#8 + 100#8) = 44#8 ∧ ¬ Machine.addFits (200#8) (100#8) ∧ Machine.addFits (100#8) (155#8)',
   [(f'{D(200)}+{D(100)} = {D(300)} \\ge 2^8', f'{B(200, 8)}\\boxplus{B(100, 8)} = {B(44, 8)}'),
    (f'{D(200)} > {D(255)}-{D(100)} = {D(155)}', r'\text{overflow test fails (no overflow while testing)}')],
   'Wrap-around arithmetic and the overflow test that avoids it.')
sq = lambda v: v * v
lhs = (sq(200 - 30) + sq(100 + 30) + 2 * 30 * (200 - 100 - 60) + 2 * 30 * 30) % 256
rhs = (sq(200) + sq(100)) % 256
assert lhs == rhs == 80
ex('reg_sqshift',
   '(200#8 - 30#8) * (200#8 - 30#8) + (100#8 + 30#8) * (100#8 + 30#8) + 2#8 * 30#8 * (200#8 - 100#8 - 2#8 * 30#8) + 2#8 * 30#8 * 30#8 = 80#8 ∧ 200#8 * 200#8 + 100#8 * 100#8 = 80#8',
   [(f'{D(170)}^2+{D(130)}^2+2\\cdot{D(30)}\\cdot{D(40)}+2\\cdot{D(30)}^2 = {D(50000)} = {D(200)}^2+{D(100)}^2',
     f'\\text{{both sides}} \\equiv {B(80, 8)} \\pmod{{2^8}}')],
   'The shift identity modulo $2^8$: the squares overflow, and both sides still agree.')
p_l = (sq(100 + 200) + sq(100 - 200)) % 256
p_r = (2 * sq(100) + 2 * sq(200)) % 256
assert p_l == p_r == 160
ex('reg_parallelogram',
   f'(100#8 + 200#8) * (100#8 + 200#8) + (100#8 - 200#8) * (100#8 - 200#8) = {p_l}#8 ∧ 2#8 * (100#8 * 100#8) + 2#8 * (200#8 * 200#8) = {p_r}#8',
   [(f'{D(300)}^2 + (-{D(100)})^2 = {D(100000)} = 2\\cdot{D(100)}^2+2\\cdot{D(200)}^2',
     f'\\text{{both sides}} \\equiv {B(p_l, 8)} \\pmod{{2^8}}')],
   'The parallelogram law modulo $2^8$: the sum and the difference both wrap.')
G0 = {0: 250, 1: 200, 2: 40}
G1 = sweep(C, [(0, 1), (1, 2)], G0)
assert [G1[i] for i in POP] == [225, 133, 132] and S(POP, G1) == 490 and 490 % 256 == 234
ex('reg_checksum',
   'pop.map (fun i => (Machine.sweepBV (10#8) [(0, 1), (1, 2)] G0 i).toNat) = [225, 133, 132] ∧ Machine.regSum pop (Machine.sweepBV (10#8) [(0, 1), (1, 2)] G0) = 234#8 ∧ Machine.regSum pop G0 = 234#8',
   [(f'({D(250)},{D(200)},{D(40)}) \\to ({D(225)},{D(133)},{D(132)}),\\ \\text{{total }}{D(490)}',
     f'\\text{{checksum }} {B(234, 8)} = {D(490)} \\bmod 2^8 \\text{{ before and after}}')],
   'The total does not fit 8 bits, but every register does, and the wrap-around checksum is unchanged.')

# --- dynamics -------------------------------------------------------------------------------
ex('run_sweep',
   'pop.map (Abstract.sweep 10 sched F0) = [26, 26, 20] ∧ pop.map (Abstract.sweep 10 sched (Abstract.sweep 10 sched F0)) = [26, 26, 20]',
   [(f'({D(40)},{D(12)},{D(20)}) \\xrightarrow{{0\\to1}} ({D(26)},{D(26)},{D(20)}) \\xrightarrow{{2\\to1}} ({D(26)},{D(26)},{D(20)})',
     f'({B(40, 8)},{B(12, 8)},{B(20, 8)}) \\to ({B(26, 8)},{B(26, 8)},{B(20, 8)})')],
   'One sweep of the running example; the second sweep changes nothing (a fixed point).')
ex('run_sums',
   'Abstract.sumOver pop F0 = 72 ∧ Abstract.sumOver pop (Abstract.sweep 10 sched F0) = 72 ∧ Abstract.sqSumOver pop F0 = 2144 ∧ Abstract.sqSumOver pop (Abstract.sweep 10 sched F0) = 1752 ∧ Abstract.excessPotential pop F0 = 416 ∧ Abstract.excessPotential pop (Abstract.sweep 10 sched F0) = 24',
   [(f'S = {D(72)} \\to {D(72)},\\ Q = {D(2144)} \\to {D(1752)},\\ E = {D(416)} \\to {D(24)}',
     f'S = {B(72, 8)},\\ Q: {B(2144)} \\to {B(1752)}')],
   'Total conserved, quadratic and excess potentials drop ($E = Q - \\lfloor S^2/n\\rfloor = 2144 - 1728$).')
ex('run_balanced',
   '∀ e ∈ sched, Abstract.sweep 10 sched F0 e.1 ≤ Abstract.sweep 10 sched F0 e.2 + 1',
   [(f'{D(26)} \\le {D(26)}+1,\\ {D(20)} \\le {D(26)}+1', r'\text{same comparisons, unsigned}')],
   'The result is balanced on every scheduled pair, as the fixed-point theorem says.')
ex('run_registers',
   'pop.map (fun i => (Machine.sweepBV (10#8) sched R0 i).toNat) = [26, 26, 20] ∧ Machine.regSum pop (Machine.sweepBV (10#8) sched R0) = 72#8',
   [(f'\\text{{same values as }}\\Sw{{P}}', f'\\text{{checksum }}{B(72, 8)}')],
   'The same sweep in 8-bit registers gives the same numbers.')
H0 = {0: 4, 1: 0, 2: 0}
comp = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
h1 = sweep(0, comp, H0); h2 = sweep(0, comp[::-1], H0)
assert [h1[i] for i in POP] == [1, 2, 1] and [h2[i] for i in POP] == [1, 1, 2]
ex('profile',
   'pop.map (Abstract.sweep 0 complete3 H0) = [1, 2, 1] ∧ pop.map (Abstract.sweep 0 complete3.reverse H0) = [1, 1, 2]',
   [(f'(4,0,0) \\to (1,2,1)\\text{{ or }}(1,1,2):\\ q = \\lfloor 4/3\\rfloor = 1,\\ 4 \\bmod 3 = 1\\text{{ agent at }}q+1',
     f'(\\texttt{{100}},0,0) \\to (\\texttt{{1}},\\texttt{{10}},\\texttt{{1}})')],
   'Order matters for who ends where, but not for the profile.')
ex('mean',
   'Abstract.excessPotential pop H0 = 11 ∧ Abstract.productiveCount 0 (fun t => if t % 3 = 0 then (0, 1) else if t % 3 = 1 then (1, 2) else (2, 0)) H0 6 = 2',
   [(f'E(4,0,0) = 16 - \\lfloor 16/3\\rfloor = {D(11)};\\ \\text{{productive steps}} \\le \\lfloor 11/2\\rfloor = 5',
     f'E = {B(11)}')],
   'Moves that go round and round: 2 productive steps, within the bound of 5.')
ex('averaging',
   'pop.map (Abstract.averageStep H0 0 1) = [4, 4, 0]',
   [(r'(4,0,0)\ \text{at doubled resolution} \to (4,4,0):\ 2\cdot 4 = 8', r'\text{doubling is a one-bit left shift}')],
   'Exact averaging at doubled resolution.')
ex('integers',
   'pop.map (Abstract.intSweep [(1, 0), (1, 2)] I0) = [-1, -1, 0] ∧ pop.map (Abstract.lift (-7) I0) = [0, 12, 7]',
   [(r'(-7,5,0) \to (-1,-1,0),\ \text{total } -2', f'\\text{{offset by }}m=-7:\\ ({B(0, 8)},{B(12, 8)},{B(7, 8)})')],
   'Integer states run as unsigned registers after subtracting the floor m.')
ex('game',
   'iteratedPayoff (grimDeviation 3 2) 5 4 0 = 24 ∧ iteratedPayoff (List.replicate 6 (Strategy.Care, Strategy.Care)) 5 4 0 = 30',
   [(f'B=5,S=4,P=0:\\ 3\\cdot 5 + (5+4) + 0 = {D(24)} < 6\\cdot 5 = {D(30)}',
     f'{B(24)} < {B(30)}')],
   'Grim trigger: defecting with two rounds left loses.')
ex('codec',
   '[3, 2, 1, 0].map (fun i : Fin 4 => (Codec.encodeNat 4 4 180 i).val) = [2, 3, 1, 0] ∧ Codec.decodeNat 4 (Codec.encodeNat 4 4 180) = 180',
   [(f'{D(180)} = 2\\cdot 4^3 + 3\\cdot 4^2 + 1\\cdot 4 + 0', f'{B(180, 8)} \\leftrightarrow (2,3,1,0)_4\\ \\text{{(two bits per digit)}}')],
   'A byte as four base-4 digits and back.')

EXAMPLE_NAMES = {e['name'] for e in EXAMPLES}
