r"""Theorem-by-theorem translation: human (base 10) and machine (base 2, w-bit) formulas.

Each entry: (lean names, human formula, machine formula). Names are suffixes of full Lean names
(resolved and checked by gen.py). Formulas are LaTeX math (inline). Macros: see preamble.tex.
"""

SECTIONS = []

def section(sid, title, intro, examples, entries, part):
    SECTIONS.append(dict(id=sid, title=title, intro=intro, examples=examples, entries=entries, part=part))

# =============================================================================================
# Part A — the translation layer (new modules)
# =============================================================================================
section('numerals', 'Positional numerals', r"""
A numeral is a digit string $d_{k-1}\dots d_0$ read in base $b$ as
$\num{d_{k-1}\dots d_0}{b}=\sum_i d_i b^i$ (Horner: $((d_{k-1}b+d_{k-2})b+\dots)b+d_0$).
Base $10$ is how people write numbers; base $2$ is how registers hold them. Every theorem
below is proved once, for every base $b\ge 2$, and specialised to $b=10$ and $b=2$.""",
['numerals_2144', 'numerals_mod'], [
 ('Numerals.ofDigits_cons',
  r'\num{d\,\delta}{10} = d\cdot 10^{|\delta|}+\num{\delta}{10}',
  r'\num{d\,\beta}{2} = d\cdot 2^{|\beta|}+\num{\beta}{2}\ \ (\text{setting the top bit})'),
 ('Numerals.ofDigits_append_digit',
  r'\num{\delta\,d}{10} = 10\cdot\num{\delta}{10}+d\ \ (\text{write a digit on the right})',
  r'\num{\beta\,d}{2} = (\num{\beta}{2}\ll 1) + d\ \ (\text{shift left, set bit } 0)'),
 ('Numerals.ofDigits_lt',
  r'\text{all } d_i\le 9 \Rightarrow \num{d_{k-1}\dots d_0}{10} < 10^{k}',
  r'k \text{ bits} \Rightarrow \num{\beta}{2} \le 2^{k}-1'),
 ('Numerals.ofDigits_toDigits Numerals.ofDigits_decimal Numerals.ofDigits_binary',
  r'\num{\mathrm{dec}(n)}{10} = n',
  r'\num{\mathrm{bin}(n)}{2} = n'),
 ('Numerals.toDigits_lt Numerals.decimal_digit_lt Numerals.binary_digit_lt',
  r'd\in\mathrm{dec}(n)\Rightarrow d\in\{0,\dots,9\}',
  r'd\in\mathrm{bin}(n)\Rightarrow d\in\{0,1\}'),
 ('Numerals.toDigits_head Numerals.toDigits_zero',
  r'n>0 \Rightarrow \mathrm{dec}(n) \text{ does not start with } 0;\quad \mathrm{dec}(0) = \texttt{0}',
  r'n>0 \Rightarrow \mathrm{bin}(n) \text{ starts with } 1;\quad \mathrm{bin}(0) = \texttt{0}'),
 ('Numerals.lt_pow_length Numerals.lt_two_pow_binary_length',
  r'n < 10^{\#\text{digits}(n)}',
  r'n < 2^{\#\text{bits}(n)}\ \ (\text{the bit length is enough})'),
 ('Numerals.decimal_eq_binary',
  r'\num{\mathrm{dec}(n)}{10} = \num{\mathrm{bin}(n)}{2}',
  r'\text{same number, two spellings}'),
 ('Numerals.last_digits',
  r'\text{the last } K \text{ digits of } n \text{ denote } n \bmod 10^{K}',
  r'\text{the low } K \text{ bits of } n \text{ denote } n \bmod 2^{K}'),
], 'A')

section('columns', 'Column arithmetic', r"""
The protocol needs addition, truncated subtraction $x\tsub y=\max(x-y,0)$, comparison, halving,
the half gap $\hg(x,y)=\lfloor(x\tsub y)/2\rfloor$ and the transfer $t=\min(x\tsub c,\hg(x,y))$.
Here each is done digit by digit, with carries, borrows and remainders, by the methods taught at
school. One proof covers every base, so in base $2$ the theorems speak about bits. There the columns
of addition and subtraction are chains of full adders and full subtractors. Written order (most
significant first) and column order (units first) are related by reversal.""",
['columns_add', 'columns_tsub', 'columns_lt', 'columns_halve', 'columns_transfer', 'columns_wrap',
 'columns_shortdiv_binary', 'full_adder'], [
 ('Columns.ofDigits_eq_valueLE_reverse Columns.valueLE_eq_ofDigits_reverse Columns.valueLE_headD_tail Columns.valueLE_append_digit',
  r'\num{d_{k-1}\dots d_0}{10} = d_0 + 10\,(d_1 + 10\,(d_2+\cdots))',
  r'\text{bit } i \text{ has weight } 2^{i}\text{, counted from the right}'),
 ('Columns.valueLE_lt',
  r'n\text{ columns of digits}\le 9 \Rightarrow \text{value} < 10^{n}',
  r'n\text{-bit word} < 2^{n}'),
 ('Columns.addColumns_spec',
  r'Z + 10^{n}\,c_{\mathrm{out}} = c_{\mathrm{in}} + X + Y',
  r'Z + 2^{n}\,c_{\mathrm{out}} = c_{\mathrm{in}} + X + Y'),
 ('Columns.addColumns_carry_le',
  r'\text{digits}\le 9,\ c_{\mathrm{in}}\le 1 \Rightarrow \text{every carry}\le 1',
  r'\text{every carry is one bit}'),
 ('Columns.ofDigits_add Columns.add_valid',
  r'\text{column sum of } X, Y = X+Y\ \ (\text{a valid numeral})',
  r'\text{the same; a last carry of } 1 \text{ is written as one more bit}'),
 ('Columns.subColumns_spec',
  r'Z + Y + \beta_{\mathrm{in}} = X + 10^{n}\,\beta_{\mathrm{out}}',
  r'Z + Y + \beta_{\mathrm{in}} = X + 2^{n}\,\beta_{\mathrm{out}}'),
 ('Columns.subColumns_borrow_iff Columns.lt_iff',
  r'\beta_{\mathrm{out}} = 1 \iff X < Y',
  r'\text{the last borrow of } X-Y \text{ is the unsigned test } X <_u Y'),
 ('Columns.subColumns_eq_sub Columns.ofDigits_tsub Columns.tsub_valid',
  r'Y\le X \Rightarrow Z = X-Y;\quad \text{written: } X\tsub Y',
  r'\text{no borrow} \Rightarrow Z = X-Y;\ \text{borrow} \Rightarrow 0'),
 ('Columns.subColumns_wrap',
  r'Z = (10^{n} - Y + X) \bmod 10^{n}\ \ (\text{ten’s complement})',
  r'Z = (2^{n} - Y + X) \bmod 2^{n}\ \ (\text{two’s complement})'),
 ('Columns.shortDiv_spec Columns.shortDiv_rem_lt Columns.shortDiv_valid',
  r'Q\cdot m + r = r_{0}\cdot 10^{k} + N,\ \ r<m',
  r'Q\cdot m + r = r_{0}\cdot 2^{k} + N'),
 ('Columns.shortDiv_binary',
  r'\text{(base 2 only)}',
  r'(\beta_{k-1}\dots\beta_0)/2 = (r_0\,\beta_{k-1}\dots\beta_1),\ \text{rem } \beta_0\ \ (x\shr 1)'),
 ('Columns.ofDigits_halve Columns.halve_valid',
  r'\text{short division by } 2 \text{ gives } \lfloor X/2\rfloor',
  r'\lfloor X/2\rfloor = X\shr 1'),
 ('Columns.ofDigits_minNum Columns.minNum_valid',
  r'\min(X,Y)\ \text{by one comparison}',
  r'\min(X,Y) = (Y<_u X)\ ?\ Y : X'),
 ('Columns.ofDigits_halfGap Columns.halfGap_valid',
  r'\hg(X,Y) = \lfloor (X\tsub Y)/2\rfloor\ \text{by hand: subtract, then halve}',
  r'\hg(X,Y) = (X\tsub Y)\shr 1'),
 ('Columns.ofDigits_transfer',
  r't = \min(X\tsub C,\ \hg(X,Y))\ \text{by hand: two subtractions, a halving, a comparison}',
  r'\text{the same on bit strings of any length}'),
 ('Columns.addColumns_two Columns.subColumns_two',
  r'\text{(base 2 only)}\ \ x+y+c = s + 2c^{\prime};\ \ x-y-b = d - 2b^{\prime},\ \ x,y,c,b\in\{0,1\}',
  r's = x\oplus y\oplus c,\ c^{\prime} = xy \lor c(x\oplus y);\ \ d = x\oplus y\oplus b,\ b^{\prime} = \bar{x}y \lor b\,\overline{x\oplus y};\ \ c^{\prime}, b^{\prime} \text{ feed the next column}'),
 ('Columns.addColumns_length Columns.addColumns_valid Columns.subColumns_length Columns.subColumns_borrow_le Columns.subColumns_valid Columns.shortDiv_length',
  r'n\text{ columns in, } n\text{ digits out, each } 0\dots 9;\ \text{borrows are } 0 \text{ or } 1',
  r'\text{bits stay bits; the word length is kept}'),
], 'A')

section('registers', 'Registers: $w$-bit machine arithmetic', r"""
A register holds a word $\rg{x}\in\{0,1\}^w$ with value $\val{\rg x}\in[0,2^w)$. The hardware operations
wrap around: $\rg x\wplus\rg y$ has value $(\val{\rg x}+\val{\rg y})\bmod 2^w$, and
$\rg x\wminus\rg y$ has value $(2^w-\val{\rg y}+\val{\rg x})\bmod 2^w$. The arithmetic of
\texttt{ccp.c}, transcribed by hand to these operations, gives the values of the $\mathbb N$
formulas, for \emph{every} width $w$. Lean does not read the C file. Its agreement
with the specifications is tested by \texttt{difftest}, and for $w=64$ CBMC checks it against a copy
of them written in C. Polynomial identities hold modulo $2^w$ for all registers, whether or not
anything overflows.""",
['reg_halfgap', 'reg_route', 'reg_high', 'reg_wrap', 'reg_sqshift', 'reg_parallelogram', 'reg_checksum', 'run_registers'], [
 ('Machine.toNat_add_wrap Machine.toNat_sub_wrap',
  r'\text{clock arithmetic: } (x+y)\bmod 2^{w},\ (2^{w}-y+x)\bmod 2^{w}',
  r'\val{\rg x\wplus\rg y} = (\val{\rg x}+\val{\rg y})\bmod 2^{w},\ \val{\rg x\wminus\rg y} = (2^{w}-\val{\rg y}+\val{\rg x})\bmod 2^{w}'),
 ('Machine.toNat_add_of_lt Machine.toNat_sub_of_le',
  r'x+y<2^{w}\Rightarrow\text{no wrap};\ y\le x\Rightarrow\text{no borrow}',
  r'\val{\rg x\wplus\rg y} = \val{\rg x}+\val{\rg y};\ \val{\rg x\wminus\rg y} = \val{\rg x}-\val{\rg y}'),
 ('Machine.toNat_allOnes',
  r'\text{largest } w\text{-bit value } = 2^{w}-1 \ (= 255 \text{ for } w=8)',
  r'\val{\rg{1}^{w}} = 2^{w}-1'),
 ('Machine.toNat_tsub', r'x\tsub y', r'\val{(\rg y\leu\rg x)\ ?\ \rg x\wminus\rg y : \rg 0} = \val{\rg x}\tsub\val{\rg y}'),
 ('Machine.toNat_halve', r'\lfloor x/2\rfloor', r'\val{\rg x\shr 1} = \lfloor\val{\rg x}/2\rfloor'),
 ('Machine.toNat_bmin Machine.toNat_bmax', r'\min(x,y),\ \max(x,y)',
  r'\val{(\rg x\leu\rg y)\,?\,\rg x:\rg y} = \min,\ \ \val{(\rg x\leu\rg y)\,?\,\rg y:\rg x} = \max'),
 ('Machine.addFits_iff', r'x+y<2^{w} \iff x\le (2^{w}-1)-y',
  r'\rg x\leu \rg{1}^{w}\wminus\rg y \iff \val{\rg x}+\val{\rg y}<2^{w}\ \ (\text{test without overflowing})'),
 ('Machine.toNat_halfGapBV Machine.halfGapBV_eq', r'\hg(x,y) = \lfloor (x\tsub y)/2\rfloor',
  r'(\rg 2\leu\rg x \land \rg y\leu\rg x\wminus\rg 2)\ ?\ (\rg x\wminus\rg y)\shr 1 : \rg 0\ =\ (\rg x\tsub\rg y)\shr 1,\ \ \text{value } \hg(\val{\rg x},\val{\rg y})'),
 ('Machine.toNat_shiftAmountBV Machine.shiftAmountBV_add_lt',
  r't = \min(x\tsub c,\hg(x,y)),\ \ y+t<2^{w}',
  r'\val{\mathrm{bmin}(\rg x\tsub\rg c,\hg(\rg x,\rg y))} = t;\ \ \val{\rg y}+t \text{ fits in } w \text{ bits}'),
 ('Machine.toNat_effectiveTransferBV', r'\min(t,\ (2^{w}-1)-y) = t',
  r'\text{the cap by the headroom } \rg{1}^{w}\wminus\rg y \text{ never binds}'),
 ('Machine.toNat_routeAidBV', r"r^{\prime} = \max(c,\ y+t \tsub (s\tsub\gamma))",
  r'\val{\mathrm{bmax}(\rg c,\ (\rg y\wplus\rg t)\tsub(\rg s\tsub\rg\gamma))} = \max(c,\ y+t\tsub(s\tsub\gamma))'),
 ('Machine.toNat_routeAidDonorBV', r"d^{\prime} = x - t", r'\val{\rg x\wminus\rg t} = \val{\rg x}-t'),
 ('Machine.guardBV_eq', r'\text{the guard’s eight inequalities on } \mathbb N',
  r'\text{the same eight tests with unsigned compares and overflow-free sums}'),
 ('Machine.toBits_routeAidSpec Machine.toBits_routeAidDonorSpec Machine.guardToolCallSpec_eq_guardBV Machine.ccpRouteAid_toBitVec Machine.ccpRouteAidDonor_toBitVec Machine.ccpGuardToolCall_eq_guardBV',
  r'\text{the specifications are the formulas above}',
  r'\text{on every type of machine word they are, as bits, the register programs above}'),
 ('Machine.toNat_guardedShiftBV Machine.toNat_sweepBV Machine.toNat_iter_sweepBV',
  r'T^{c}_{uv}f,\ \Sw{P}f,\ \Sw{P}^{k}f',
  r'\val{\Swr{P}\rg F} = \Sw{P}\val{\rg F},\ \ \val{(\Swr{P})^{k}\rg F} = \Sw{P}^{k}\val{\rg F}\ \ (\text{for every state})'),
 ('Machine.toBits_routeSweep',
  r'f\ge c \Rightarrow \text{the pair updates in a loop give } \Sw{P}f;\ \ \text{else, } c=10:\ (12,0)\to(10,10)\ne(10,2)',
  r'\rg c\leu\rg F_i\ \forall i \Rightarrow \text{the pair updates in a loop give } \Swr{P}\rg F'),
 ('Machine.sumOver_sweepBV', r'S(\Sw{P}f) = S(f)', r'\textstyle\sum_i \val{(\Swr{P}\rg F)_i} = \sum_i\val{\rg F_i}'),
 ('Machine.sweepBV_eq_self_iff', r'\Sw{P}f = f \iff \forall (u,v)\in P:\ f_u\le c\ \lor\ f_u\le f_v+1',
  r'\Swr{P}\rg F = \rg F \iff \forall (u,v)\in P:\ \val{\rg F_u}\le\val{\rg c}\ \lor\ \val{\rg F_u}\le\val{\rg F_v}+1'),
 ('Machine.sweepBV_stabilises', r'k\ge\lfloor E(f)/2\rfloor \Rightarrow \Sw{P}(\Sw{P}^{k}f)=\Sw{P}^{k}f',
  r'k\ge\lfloor E(\val{\rg F})/2\rfloor \Rightarrow \Swr{P}\text{ fixes }(\Swr{P})^{k}\rg F'),
 ('Machine.toNat_reg Machine.reg_add Machine.reg_mul Machine.reg_sub Machine.reg_toNat',
  r'n\mapsto n\bmod 2^{w}\ \text{respects } +,\ \times,\ \text{and } - \text{ without borrow}',
  r'\rg{[a+b]} = \rg{[a]}\wplus\rg{[b]},\ \rg{[ab]} = \rg{[a]}\wtimes\rg{[b]},\ \rg{[\val{\rg x}]} = \rg x'),
 ('Machine.reg_addColumns Machine.reg_subColumns',
  r'\text{(base 2 only)}\ \ \text{columns of bits and registers do the same sums}',
  r'w \text{ columns of } X+Y \text{ hold } \rg{[X]}\wplus\rg{[Y]};\ \ w \text{ columns of } X-Y \text{ hold } \rg{[X]}\wminus\rg{[Y]}'),
 ('Machine.sq_shift_identity_reg', r'(x-d)^2+(y+d)^2+2d(x-y-2d)+2d^2 = x^2+y^2',
  r'\text{the same with } \wplus,\wminus,\wtimes\text{, for all registers}'),
 ('Machine.bracket_eq_reg', r'x\in\{q,q+1\}\Rightarrow (2q+1)x = x^2+q(q+1)',
  r'\rg x\in\{\rg q,\ \rg q\wplus\rg 1\} \Rightarrow \text{the same with } \wplus,\wtimes'),
 ('Machine.parallelogram_reg', r'(x+y)^2+(x-y)^2 = 2x^2+2y^2',
  r'\text{the same with } \wplus,\wminus,\wtimes\text{, for all registers}'),
 ('Machine.pair_total_reg', r"y\ge c,\ s\le\gamma \Rightarrow d^{\prime} + r^{\prime} = x+y",
  r"\rg c\leu\rg y,\ \rg s\leu\rg\gamma \Rightarrow \rg{d}^{\prime}\wplus\rg{r}^{\prime} = \rg x\wplus\rg y"),
 ('Machine.regSum_eq_reg Machine.regSum_sweepBV', r'\text{total } S(f) \text{ is conserved}',
  r'\text{checksum } \rg F_1\wplus\cdots\wplus\rg F_n = S(\val{\rg F})\bmod 2^{w}\ \text{is unchanged by } \Swr{P}'),
 ('Machine.regSum_move',
  r'(f_u, f_v)\mapsto(f_u-t,\ f_v+t) \text{ keeps } S(f)\text{, for any } t\le f_u',
  r'(\rg F_u,\rg F_v)\mapsto(\rg F_u\wminus\rg t,\ \rg F_v\wplus\rg t) \text{ keeps the checksum: it does not show that } \rg t \text{ was right}'),
], 'A')

# =============================================================================================
# Part B — the library read in base 10 and base 2
# =============================================================================================
# Base-2 lines of Part I. Most theorems here are about natural numbers; on a machine they speak about
# the numbers held in the registers. A register theorem is cited only where Part A proves one.
NUM = r"\text{the statement for the numbers } f_i=\val{\rg F_i} \text{ in the registers}"
SWP = r"\text{the statement for } f=\val{\rg F}\text{; by \texttt{toNat\_sweepBV} register sweeps compute } \Sw{P}f"

section('algebra', 'Algebra', r"""
Sums are left folds $x_1+\dots+x_n$ in an ordered commutative monoid. On a machine such a fold is
an accumulator loop; in $w$-bit registers the loop gives the total modulo $2^w$
(\texttt{regSum\_eq\_reg}).""", [], [
 ('Algebra.foldSum_perm', r'\text{reordering the terms does not change a sum}', r'\text{the total does not depend on the order in which an accumulator loop visits the terms}'),
 ('Algebra.foldSum_append', r'\textstyle\sum(xs\mathbin{+\!\!+}ys) = \sum xs + \sum ys', r'\text{one loop may be split into two passes}'),
 ("if_pos' if_neg'", r'\text{a decided condition selects its branch}', r'\text{a branch on a computed flag}'),
], 'B')

section('quadratic', 'Quadratic identities', r"""
The potential arguments rest on a few identities and inequalities about squares.""", ['reg_sqshift'], [
 ('Abstract.sq_transfer', r'd\le x\tsub y\Rightarrow (x-d)^2+(y+d)^2+2d(x-y-d) = x^2+y^2;\ \ 26^2+26^2+2\cdot 14\cdot 14 = 40^2+12^2',
  r'\text{for } 2d\le x\tsub y\text{, mod } 2^{w}: \texttt{sq\_shift\_identity\_reg}'),
 ('Abstract.sq_shift_identity', r'2d\le x\tsub y\Rightarrow (x-d)^2+(y+d)^2+2d(x-y-2d)+2d^2 = x^2+y^2;\ \ 100+64+12+18 = 194 = 169+25',
  r'\text{mod } 2^{w}: \texttt{sq\_shift\_identity\_reg}'),
 ('Abstract.two_mul_le_sq_add_sq', r'2ay\le y^2+a^2;\ \ 42\le 58', r'\text{the statement for the numbers in the registers}'),
 ('Abstract.bracket_le', r'(2q+1)x\le x^2+q(q+1)', r'\text{the statement for the numbers in the registers}'),
 ('Abstract.bracket_eq', r'x\in\{q,q+1\}\Rightarrow(2q+1)x = x^2+q(q+1);\ \ \text{e.g. } 9\cdot 5 = 25+20', r'\text{mod } 2^{w}: \texttt{bracket\_eq\_reg}'),
], 'B')

section('iteration', 'Iteration and termination', r"""
$T^k$ is $T$ applied $k$ times. A natural-number potential that falls at every step which changes
something bounds the number of such steps; on a machine this is a loop bound.""", [], [
 ('Abstract.iter_conserves', r'W(Tx)=W(x)\ \forall x\Rightarrow W(T^{k}x)=W(x)', r'\text{a loop invariant}'),
 ('Abstract.iter_antitone', r'V(Tx)\le V(x)\ \forall x\Rightarrow V(T^{k}x)\le V(x)', r'\text{a non-increasing loop variant}'),
 ('Abstract.iter_preserves', r'(Q(x)\Rightarrow Q(Tx))\ \forall x\ \text{gives}\ Q(x)\Rightarrow Q(T^{k}x)', r'\text{an inductive invariant}'),
 ('Abstract.exists_stall', r'g\ \text{non-decreasing},\ g(n)<g(0)+n\Rightarrow\exists j<n:\ g(j+1)=g(j)', r'\text{pigeonhole on a counter}'),
 ('Abstract.stabilises_with_drop', r'\text{each step lowers } V \text{ by at least } m \text{ or changes nothing};\ V(x)<m(n+1)\Rightarrow T(T^{n}x)=T^{n}x', r'\text{a loop that changes nothing after } n \text{ iterations}'),
 ('Abstract.stabilises_within_half', r'\text{the case } m=2:\ \ n\ge\lfloor V(x)/2\rfloor\Rightarrow T(T^{n}x)=T^{n}x', r'\text{nothing changes after } V(x)\shr 1 \text{ iterations}'),
], 'B')

section('sums', 'Totals and potentials', r"""
For a state $f$ on accounts $L$ ($n=|L|$): total $S(f)=\sum f_i$, quadratic potential
$Q(f)=\sum f_i^2$, and excess $E(f)=Q(f)-\lfloor S(f)^2/n\rfloor$, which is $0$ exactly when all
amounts are equal.""", ['run_sums'], [
 ('Abstract.sumOver_le', r'f_i\le g_i\ \forall i\in L \Rightarrow S(f)\le S(g)', NUM),
 ('Abstract.sumOver_indicator', r'i\in L\Rightarrow S(c\cdot\mathbf 1_i) = c', r'\text{one nonzero register}'),
 ('Abstract.sumOver_update_one Abstract.sumOver_update_two', r'\text{changing one (two) entries changes } S \text{ by the difference}', r'\text{the total is updated from the changed registers alone}'),
 ('Abstract.two_mul_sumOver_le', r'2aS\le Q+na^2', NUM),
 ('Abstract.sq_sumOver_le Abstract.sq_sumOver_div_le', r'S^2\le n\,Q;\ \ \lfloor S^2/n\rfloor\le Q\ \ (72^2 = 5184 \le 3\cdot 2144)', NUM),
 ('Abstract.sq_sumOver_eq_iff Abstract.excessPotential_eq_zero_iff', r'S^2 = n\,Q\iff E(f)=0\iff f_i=f_j\ \forall i,j\in L', NUM),
 ('Abstract.excessPotential_add_sqSumOver', r'S(g)=S(f)\Rightarrow E(g)+Q(f)=E(f)+Q(g);\ \ 24+2144 = 416+1752', NUM),
], 'B')

section('shift', 'One move: bounded shifts', r"""
A shift moves $d$ units from $u$ to $v$. The guarded move $T^{c}_{uv}$ moves
$t=\min(f_u\tsub c,\hg(f_u,f_v))$: it takes the giver neither below the floor $c$ nor past the
midpoint. A perturbed move is a guarded move followed by $f_v\mapsto\max(c,\ f_v\tsub(e\tsub b))$: a
perturbation $e$ costs the receiver what exceeds the allowance $b$, and a receiver still below $c$
is lifted to $c$ by units taken from nobody.""", ['reg_halfgap', 'columns_transfer'], [
 ('Abstract.sumOver_shift', r'u\ne v \text{ in } L,\ d\le f_u\Rightarrow S(\text{shift}) = S(f)', NUM),
 ('Abstract.sqSumOver_shift_add', r'u\ne v \text{ in } L\Rightarrow Q(\text{shift})+f_u^2+f_v^2 = Q(f)+(f_u\tsub d)^2+(f_v+d)^2', NUM),
 ('Abstract.sqSumOver_shift_drop', r'0<d<f_u\tsub f_v\Rightarrow Q(\text{shift})+2\le Q(f)', NUM),
 ('Abstract.shiftAmount_eq_halfGap', r'c\le f_v\Rightarrow t=\hg(f_u,f_v)', r'\text{the comparison with } \rg x\tsub\rg c \text{ does not change } \rg t'),
 ('Abstract.sumOver_guardedShift', r'S(T^{c}_{uv}f)=S(f);\ \ 26+26 = 40+12', r'\text{for sweeps: } \texttt{sumOver\_sweepBV}'),
 ('Abstract.guardedShift_floor', r'\min(c,f_k)\le(T^{c}_{uv}f)_k \text{ for every account } k;\ \ c=10:\ (12,0)\to(10,2)', r'\text{the statement for } f=\val{\rg F}\text{, by } \texttt{toNat\_guardedShiftBV}'),
 ('Abstract.guardedShift_drop_or_eq', r'Q(T^{c}_{uv}f)+2\le Q(f)\ \lor\ T^{c}_{uv}f=f', r'\text{the statement for } f=\val{\rg F}\text{, by } \texttt{toNat\_guardedShiftBV}'),
 ('Abstract.excessPotential_guardedShift_drop', r't>0\Rightarrow E(T^{c}_{uv}f)+2\le E(f)', r'\text{the statement for } f=\val{\rg F}\text{, by } \texttt{toNat\_guardedShiftBV}'),
 ('Abstract.perturbedShift_floor', r"f^{\prime} \text{ the state after a perturbed move}:\ \ \min(c,f_k)\le f^{\prime}_k \text{ for every } k", r'\text{the receiver register ends at or above } \rg c'),
 ('Abstract.perturbedShift_eq_of_le', r"c\le f_v,\ e\le b\Rightarrow f^{\prime}=T^{c}_{uv}f", NUM),
 ('Abstract.sumOver_perturbedShift', r"S(f^{\prime})+\min(e\tsub b,\ g_v\tsub c) = S(f)+(c\tsub g_v),\ \ g=T^{c}_{uv}f;\ \ c=5,\ e=b=0:\ (0,0)\to(0,5)", r"\text{the last term is the final } \max(\rg c,\cdot) \text{ in } \texttt{ccp.c}"),
 ('Abstract.sumOver_perturbedShift_le Abstract.sumOver_le_perturbedShift_add', r"c\le f_v\Rightarrow S(f^{\prime})\le S(f);\ \ \text{always } S(f)\le S(f^{\prime})+(e\tsub b)", NUM),
], 'B')

section('sweep', 'Sweeps: one pass over a schedule', r"""
$\Sw{P}$ applies $T^{c}_{uv}$ for each $(u,v)$ of the schedule $P$ in order. A schedule is
supported if all its accounts are in $L$. Nothing is assumed about the state unless it is said.""", ['run_sweep', 'run_balanced'], [
 ('Abstract.sweep_sumOver', r'S(\Sw{P}f)=S(f)', r'\texttt{sumOver\_sweepBV}'),
 ('Abstract.sweep_floor', r'\min(c,f_k)\le(\Sw{P}f)_k \text{ for every account } k', SWP),
 ('Abstract.sweep_floor_idle', r'c\le f_i\ \forall i\in L\Rightarrow \text{the sweep with floor } c \text{ is the sweep with floor } 0', SWP),
 ('Abstract.sweep_drop_or_eq Abstract.sweep_excess_drop_or_eq', r'Q\ (\text{and } E)\ \text{drops by}\ge 2\ \lor\ \Sw{P}f=f', SWP),
 ('Abstract.sweep_eq_self_iff_stuck_or_close', r'\Sw{P}f=f\iff\forall(u,v)\in P:\ f_u\le c\ \lor\ f_u\le f_v+1', SWP),
 ('Abstract.sweep_eq_self_iff_balanced', r'c\le f_v\ \forall(u,v)\in P\Rightarrow(\Sw{P}f=f\iff f_u\le f_v+1\ \forall(u,v)\in P);\ \ 26\le 27,\ 20\le 27', r'\texttt{sweepBV\_eq\_self\_iff}'),
 ('Abstract.sweep_settled_from Abstract.sweep_stabilises_excess', r'k\ge\lfloor E/2\rfloor\Rightarrow\Sw{P}(\Sw{P}^{k}f)=\Sw{P}^{k}f;\ \ E=416:\ k\ge 208', r'\texttt{sweepBV\_stabilises}'),
 ('Abstract.sweep_reaches_balanced', r'c\le f_i\ \forall i\in L,\ k\ge\lfloor E/2\rfloor\Rightarrow(\Sw{P}^{k}f)_u\le(\Sw{P}^{k}f)_v+1\ \forall(u,v)\in P', r'\text{the statement for } f=\val{\rg F}\text{, by } \texttt{toNat\_iter\_sweepBV}'),
], 'B')

section('spread', 'Settled states on a network', r"""
A walk goes along scheduled pairs, each from giver to receiver. A state is settled if
$\Sw{P}f=f$. In a settled state the amounts fall by at most one per step of a walk, as long as
they stay above the floor.""", [], [
 ('Abstract.Walk.spread', r'f \text{ settled},\ i\leadsto k \text{ in } n \text{ steps}\Rightarrow f_i\le f_k+n\ \lor\ f_i<c+n', NUM),
 ('Abstract.sweep_reaches_spread_le', r'c\le f_i\ \forall i\in L,\ \text{walks}\le D,\ k\ge\lfloor E/2\rfloor\Rightarrow(\Sw{P}^{k}f)_i\le(\Sw{P}^{k}f)_j+D\ \forall i,j\in L', SWP),
 ('Abstract.sweep_reaches_floor_of_total', r'\text{walks}\le D,\ S\ge n\,(c+(D\tsub 1)),\ k\ge\lfloor E/2\rfloor\Rightarrow c\le(\Sw{P}^{k}f)_i\le(\Sw{P}^{k}f)_j+D\ \forall i,j\in L', SWP),
 ('Abstract.diameter_law_tight', r'\text{no walk } i\leadsto k \text{ shorter than } D\Rightarrow\exists g\ge c \text{ settled}:\ g_i=g_k+D;\ \ (10,11,12,13,14) \text{ on a line}', NUM),
 ('Abstract.settled_gap_le_iff', r'(g_i\le g_k+D \text{ for every settled } g\ge c)\iff\text{some walk } i\leadsto k \text{ has at most } D \text{ steps}', NUM),
], 'B')

section('relabel', 'Relabelling', r"""
Renaming accounts by a bijection $\sigma$ changes nothing that matters.""", [], [
 ('Abstract.sumOver_relabel Abstract.sqSumOver_relabel', r'S,\ Q\ \text{do not change under renaming}', r'\text{the registers may be permuted}'),
 ('Abstract.sweep_relabel', r'\Sw{\sigma P}(f\circ\sigma^{-1}) = (\Sw{P}f)\circ\sigma^{-1}', SWP),
], 'B')

section('residues', 'Residues: the C arithmetic in $\\mathbb N$', r"""
Three facts about the formulas that the fixed-width code computes.""", ['reg_high'], [
 ('Abstract.cap_inactive', r'x<M\Rightarrow\min(t,\ M-1\tsub y) = t', r'M=2^{w}:\ \texttt{toNat\_effectiveTransferBV}'),
 ('Abstract.shifted_target_lt', r'x,y,c<M\Rightarrow\max(c,\ y+t\tsub p)<M', r'M=2^{w}:\ \texttt{toNat\_routeAidBV}'),
 ('Abstract.pair_total_preserved', r'c\le y,\ e\le b\Rightarrow (x-t)+\max(c,\ y+t\tsub(e\tsub b)) = x+y;\ \ 26+26 = 40+12', r'\texttt{pair\_total\_reg}'),
], 'B')

section('digits', 'Fixed-width digit words', r"""
A word of $K$ base-$R$ digits stores $n\bmod R^K$.""", ['codec'], [
 ('Abstract.valueOf_digitsOf', r'\text{value of the } K \text{ digits of } n = n\bmod R^{K}', r'R=2:\ \text{truncation to } K \text{ bits}'),
 ('Abstract.digitsOf_valueOf', r'\text{digits of the value of a word} = \text{the word}', r'\text{bit pattern round-trip}'),
 ('Abstract.mod_mul_of_pos', r'a,b>0\Rightarrow x\bmod ab = x\bmod a + a\,(\lfloor x/a\rfloor\bmod b)', r'a=2^{i}:\ \text{low bits, then next bits}'),
], 'B')

section('schedules', 'Any order of moves', r"""
A run makes a guarded move on some pair $s(t)$ at each step $t$, in any order and from any start.
A step is productive if it moves something. Runs have no register version in Part~A; the base-2
lines speak about the numbers held in the registers.""", ['mean'], [
 ('Abstract.run_sumOver', r'S(\text{run}_t)=S(f)', NUM),
 ('Abstract.run_floor', r'\min(c,f_k)\le(\text{run}_t)_k \text{ for every account } k \text{ and time } t', NUM),
 ('Abstract.run_floor_idle', r'c\le f_i\ \forall i\in L\Rightarrow\text{the run with floor } c \text{ is the run with floor } 0', NUM),
 ('Abstract.excessPotential_run_add', r'E(\text{run}_t)+2\cdot\#\text{productive}\le E(f)', NUM),
 ('Abstract.productiveCount_le', r'\#\text{productive steps}\le\lfloor E(f)/2\rfloor;\ \ 2\le 5', r'\text{a counter of productive steps never exceeds } E(f)\shr 1'),
 ('Abstract.run_stays_of_settled', r'\text{every pair used from } T \text{ on is settled at } T\Rightarrow\text{run}_t=\text{run}_T\ \ (t\ge T)', NUM),
 ('Abstract.windowed_run_settles Abstract.fair_run_reaches_balanced', r'\text{each pair of } P \text{ within every } W \text{ steps}\Rightarrow\exists T\le W\lfloor E/2\rfloor:\ f_u\le c\,\lor\,f_u\le f_v+1\ \text{on } P \text{ at } T;\ \text{no other pair used}\Rightarrow\text{run}_t=\text{run}_T\ \ (t\ge T)', NUM),
 ('Abstract.recurrent_run_settles', r'\text{each pair of } P \text{ keeps coming back}\Rightarrow\text{the same at some time } T\text{, with no bound on } T', NUM),
 ('Abstract.excessPotential_run_add_runSqVolume Abstract.sqSumOver_run_add_runSqVolume', r'd_k \text{ moved at step } k:\ \ E(\text{run}_t)+2\textstyle\sum d_k^2\le E(f)', NUM),
 ('Abstract.runVolume_sq_le', r'V=\textstyle\sum d_k,\ m=\#\text{productive}:\ \ V^2\le m\sum d_k^2', NUM),
 ('Abstract.two_runVolume_sq_le', r'2V^2\le m\cdot E(f);\ \ (10,0):\ 2\cdot 5^2=1\cdot 50', r'2\cdot 101_2^{\,2}=1\cdot 110010_2'),
 ('Abstract.runVolume_sq_eq_iff', r'V^2=m\textstyle\sum d_k^2\iff\text{all productive steps moved the same amount}', NUM),
 ('Abstract.two_runVolume_sq_eq_iff', r'2V^2=m\cdot E(f)\iff m=0\text{, or: the productive steps moved equal amounts,}\ \allowbreak\text{each levelled its pair,}\ \allowbreak\text{and the run ends with all of } L \text{ equal}', NUM),
], 'B')

section('logclock', 'A settling bound in the number of bits', r"""
The bound $\lfloor E/2\rfloor$ grows with the square of the amounts; the bounds here grow with the number
of their bits. Any two of the $n$ accounts are joined by a walk of at most $D$ steps, and the start
is any state with $Q(f)<2^{b}$. The constant is crude: for small amounts $\lfloor E/2\rfloor$ is the
smaller bound.""", [], [
 ('Abstract.windowed_run_settles_log', r'\text{each pair within every } W \text{ steps}\Rightarrow\text{settled at some } T\le(18\,n\,D^2\,W\,b)\,W;\ \text{no other pair used}\Rightarrow\text{run}_t=\text{run}_T\ \ (t\ge T)', NUM),
 ('Abstract.iter_sweep_eq_run', r'\Sw{P}^{k}f=\text{the first } k\,|P| \text{ steps of the run that cycles through } P', SWP),
 ('Abstract.sweep_settled_log', r'k\ge 18\,n\,D^2\,|P|\,b\Rightarrow\Sw{P}(\Sw{P}^{k}f)=\Sw{P}^{k}f', r'\text{the statement for } f=\val{\rg F}\text{, by } \texttt{toNat\_iter\_sweepBV}'),
 ('Abstract.sweep_settled_bits', r'n\le 2^{j},\ f_i<2^{w}:\ \ k\ge 18\,n\,D^2\,|P|\,(2w+j)\Rightarrow\Sw{P}(\Sw{P}^{k}f)=\Sw{P}^{k}f', r'\val{\rg F_i}<2^{w} \text{ holds of itself;}\ \allowbreak\text{by \texttt{toNat\_iter\_sweepBV} the numbers in the registers settle as stated}'),
], 'B')

section('profile', 'Where a complete schedule ends', r"""
A schedule is complete if it contains every ordered pair of distinct accounts of $L$. Write
$q=\lfloor S/n\rfloor$. The start is arbitrary: accounts may begin below the floor $c$.""", ['profile'], [
 ('Abstract.countVal_of_close', r'|f_i-f_j|\le 1 \text{ on } L\Rightarrow\#\{f_i=q+1\}=S\bmod n,\ \ \#\{f_i=q\}=n-(S\bmod n)', NUM),
 ('Abstract.sqSumOver_minimal_iff', r'(Q(f)\le Q(g) \text{ whenever } S(g)=S(f))\iff|f_i-f_j|\le 1\ \forall i,j\in L', NUM),
 ('Abstract.sweep_reaches_profile', r'P \text{ complete},\ S\ge nc,\ k\ge\lfloor E/2\rfloor\Rightarrow(\Sw{P}^{k}f)_i\in\{q,q+1\},\ \text{exactly } S\bmod n \text{ of them } q+1;\ \ (4,0,0)\to(1,2,1)', SWP),
 ('Abstract.sweep_reaches_floor_iff', r'P \text{ complete}:\ \ (\exists k:\ (\Sw{P}^{k}f)_i\ge c\ \forall i\in L)\iff S\ge nc;\ \ c=10:\ (40,3,12)\to(19,18,18)', SWP),
 ('Abstract.sweep_short_total', r'P \text{ complete},\ S<nc,\ k\ge\lfloor E/2\rfloor\Rightarrow(\Sw{P}^{k}f)_i\le c\ \forall i\in L', SWP),
 ('Abstract.recurrent_run_reaches_profile', r'S\ge nc,\ \text{every ordered pair keeps coming back in any order}\Rightarrow\text{the same final counts, for good}', NUM),
], 'B')

section('mean', 'Distance from the mean', r"""
How far each amount lies from the mean $S/n$, without division.""", [], [
 ('Abstract.near_mean_of_spread', r'|f_i-f_j|\le D \text{ on } L\Rightarrow|n f_i-S|\le(n-1)D;\ \ (5,0,0):\ |15-5|=2\cdot 5', NUM),
 ('Abstract.sweep_within_one_of_mean', r'P \text{ complete},\ S\ge nc,\ k\ge\lfloor E/2\rfloor\Rightarrow|n\,(\Sw{P}^{k}f)_i-S|<n', SWP),
], 'B')

section('averaging', 'Exact averaging', r"""
One step of exact averaging. At doubled scale the midpoint is a whole number:
$(f_u,f_v)\mapsto(f_u+f_v,\ f_u+f_v)$ and all others doubled.""", ['averaging'], [
 ('Abstract.parallelogram', r'2(x+y)^2+2|x-y|^2 = (2x)^2+(2y)^2', r'\texttt{parallelogram\_reg} \text{ (mod } 2^{w})'),
 ('Abstract.averageStep_eq_double_iff', r'\text{avg}(f) = 2f\iff f_u=f_v', NUM),
 ('Abstract.sumOver_averageStep', r'S(\text{avg}(f)) = 2S(f)', r'\text{doubling is a one-bit left shift of the total}'),
 ('Abstract.sqSumOver_averageStep', r'Q(\text{avg}(f))+2|f_u-f_v|^2 = 4Q(f)', NUM),
 ('Abstract.guardedShift_eq_rounded_average', r'c\le f_v\le f_u,\ u\ne v\Rightarrow T^{c}_{uv}:(f_u,f_v)\mapsto\bigl(\lceil(f_u+f_v)/2\rceil,\ \lfloor(f_u+f_v)/2\rfloor\bigr)', r'\text{the statement for } f=\val{\rg F}\text{, by } \texttt{toNat\_guardedShiftBV}'),
], 'B')

section('integers', 'Integer states', r"""
Amounts may be negative and there is no floor. Counted from any level $m$ below all of them (the
lift), integer moves are natural-number moves with floor $0$; on a machine this is the offset
(bias) encoding.""", ['integers'], [
 ('Abstract.lift_intSweep Abstract.intSweep_eq', r'm\le F_i\ \forall i\in L\Rightarrow\text{lift}(\text{integer sweep of } F)=\Sw{P}(\text{lift } F)', r'\text{store } F-m \text{ unsigned; add } m \text{ back on reading}'),
 ('Abstract.intSum_intSweep', r'\text{the integer total is conserved};\ \ -7+5+0 = -2 = -1-1+0', r'\text{the statement for the numbers } F_i=m+\val{\rg F_i}'),
 ('Abstract.intSweep_eq_self_iff', r'\text{unchanged by a sweep}\iff F_u\le F_v+1\ \forall(u,v)\in P', r'\text{the offset cancels: compare } \val{\rg F_u} \text{ with } \val{\rg F_v}+1'),
 ('Abstract.intSweep_settled_from', r'E(F)=\textstyle\sum F_i^2-\lfloor(\sum F_i)^2/n\rfloor:\ \ \text{every sweep after the first } \lfloor E/2\rfloor \text{ changes nothing}', r'\text{the statement for the numbers } F_i=m+\val{\rg F_i}'),
], 'B')

section('game', 'A two-player game', r"""
Payoffs: mutual Care gives each $B$; defecting against a carer gives $(B+S)\tsub P$; otherwise $0$.
Being let down costs nothing in this table. Payoffs over several rounds are added up.
The theorems are about natural numbers; the base-2 lines read them for the numbers that registers
hold.""", ['game'], [
 ('care_nash_equilibrium', r'S\le P\Rightarrow\text{mutual Care is an equilibrium}', r"\val{\rg S}\le\val{\rg P}\Rightarrow(\val{\rg B}+\val{\rg S})\tsub\val{\rg P}\le\val{\rg B}"),
 ('isNash_iff', r'0<B:\ \ (C,C)\iff S\le P;\ \ (D,D)\text{ always};\ \ (C,D),(D,C)\iff P\le S', r"\text{the same tests on }\val{\rg S},\val{\rg P}"),
 ('strict_nash_profile_iff', r'(a,b)\text{ strict equilibrium}\iff a=b=C,\ 0<B,\ S<P', r"0<\val{\rg B},\ \val{\rg S}<\val{\rg P}"),
 ('care_care_pareto', r'0<B,\ \text{both get at least } B\Rightarrow a=b=C', r"\text{the same for the numbers held}"),
 ('iterated_any_moves_le', r'S\le P,\ \text{the other plays fixed moves}\Rightarrow\text{always caring earns the most}', r"\text{per round } (\val{\rg B}+\val{\rg S})\tsub\val{\rg P}\le\val{\rg B}\text{, summed}"),
 ('grim_deviation_unprofitable grim_deviation_profitable', r'\text{a first defection with } r \text{ rounds left does not pay}\iff S\le P+rB;\ \ 24<30', r"\val{\rg S}\le\val{\rg P}+r\val{\rg B};\ \ \rg{1\,1000} <_u \rg{1\,1110}"),
 ('againstGrim_eq_grimDeviation', r'\text{grim trigger against } C^{t}D^{r+1}:\ \ (C,C)^{t}\,(D,C)\,(D,D)^{r}', r"\text{a statement about lists of moves; no numbers}"),
 ('care_best_reply_to_grim_iff', r'n+1\text{ known rounds: always caring is a best reply to grim trigger}\iff S\le P', r"\val{\rg S}\le\val{\rg P}"),
 ('partial_care_exact', r'q((B+S)\tsub P)\le qB+wB\iff qS\le qP+wB', r"\text{the same for the numbers held}"),
 ('care_forgives', r'0<w,\ P<B+S\Rightarrow q\cdot 0+w\cdot 0<q\cdot 0+w((B+S)\tsub P)', r"\text{the same for the numbers held}"),
 ('pairEnergy_lt_iff', r'd\le a:\ \ (a-d)^2+(b+d)^2<a^2+b^2\iff 0<d\ \text{and}\ b+d<a', r"\text{the same for the numbers held}"),
 ('optimalDelta_optimal', r'd\le a,\ h=\lfloor(a\tsub b)/2\rfloor:\ \ (a-h)^2+(b+h)^2\le(a-d)^2+(b+d)^2', r"h=(\val{\rg a}\tsub\val{\rg b})\shr 1"),
], 'B')

section('network', 'Mutual aid in a group', r"""
A population is a list of agents without repeats; the total is $S$, the sum of squares $Q$, the
excess $E=Q-\lfloor S^2/n\rfloor$. The mutual-aid step is the guarded move with floor $f_{\min}$; a pass
over a schedule is a sweep.""", ['run_sweep', 'run_sums'], [
 ('Network.transfer_systemEnergy_lt', r'0<d<f_u\tsub f_v\Rightarrow Q\text{ falls}', r"0<\val{\rg d}<\val{\rg F_u}\tsub\val{\rg F_v}"),
 ('Network.mutualAidStep_spec', r'f_v+2\le f_u\Rightarrow \text{move } \min(f_u\tsub f_{\min},\lfloor(f_u-f_v)/2\rfloor)', r'\texttt{halfGapBV}, \texttt{shiftAmountBV}'),
 ('Network.mutualAidShockStep_eq_of_healed Network.mutualAidShockStep_eq_of_resilience', r'f_{\min}\le f_v,\ e\le\gamma\ (\text{or } e=h+s,\ h\le\eta,\ s\le\xi,\ \xi+\eta\le\gamma)\Rightarrow\text{the shock changes nothing}', r"\val{\rg e}\le\val{\rg\gamma}"),
 ('Network.iteratedScheduleStep_floor', r'\min(f_{\min},F_k)\le F^{(m)}_k', r"\min(\val{\rg c},\val{\rg F_k})\le\text{the number held after } m \text{ passes}"),
 ('Network.scheduleStep_fixed_iff_balanced', r'f_{\min}\le f_v\ \forall(u,v):\ \ \text{unchanged by a pass}\iff f_u\le f_v+1\ \forall (u,v)', r"\val{\rg F_u}\le\val{\rg F_v}+1"),
 ('Network.iteratedScheduleStep_settled', r'\text{every pass after the first }\lfloor E/2\rfloor\text{ changes nothing}', r"E \text{ of the numbers held}"),
 ('Network.iteratedScheduleStep_reaches_balanced Network.iteratedScheduleStep_reaches_spread_le', r'f_{\min}\le F_i\ \forall i,\ k\ge\lfloor E/2\rfloor\Rightarrow F^{(k)}_u\le F^{(k)}_v+1,\ \ \text{spread}\le D', r"\text{the same for the numbers held after } k \text{ passes}"),
 ('Network.shockStreamStep_eq_scheduleStep_of_healed', r'\text{each shock}\le\text{its own buffer}\Rightarrow\text{the stream is the plain schedule}', r"\val{\rg{e_t}}\le\val{\rg{\gamma_t}}\text{ for every event}"),
 ('Network.shockStreamStep_totalMass_le Network.totalMass_le_shockStreamStep_add', r'f_{\min}\le F_i\ \forall i\Rightarrow S^{\prime}\le S;\ \ \text{always } S\le S^{\prime}+\textstyle\sum(e_t\tsub\gamma_t)', r"\textstyle\sum\val{\rg F}\le\sum\val{\rg F^{\prime}}+\sum(\val{\rg{e_t}}\tsub\val{\rg{\gamma_t}})"),
 ('Network.drainStream_eq_scheduleStep', r'f_{\min}\le F_v,\ \textstyle\sum e_t\le\text{reserve}\Rightarrow\text{the stream is the plain schedule};\ \ 4+4>4', r"\textstyle\sum\val{\rg{e_t}}\le\text{the reserve held}"),
 ('Network.drainStream_eq_scheduleStep_iff', r'f_{\min}<F_v \text{ for every receiver } v:\ \ \text{the stream is the plain schedule}\iff\textstyle\sum e_t\le\text{reserve}', r"\textstyle\sum\val{\rg{e_t}}\le\text{the reserve held}"),
], 'B')

section('outcomes', 'Where mutual aid ends', r"""
The results of Part I on any order of moves and on the end state, for a group of $n$ agents with
total $S$ and excess $E$. The base-2 lines speak of the numbers that registers hold.""", ['profile', 'mean'], [
 ('Outcomes.mutualAid_productive_steps_le', r'\#\{\text{steps that move something}\}\le\lfloor E/2\rfloor', r"\text{the same count, with } E \text{ of the numbers held}"),
 ('Outcomes.mutualAid_fair_reaches_balanced', r'\text{every route in every } W \text{ steps, } f_{\min}\le F_i\Rightarrow\text{balanced at some } T\le\lfloor E/2\rfloor W', r"\val{\rg F_u}\le\val{\rg F_v}+1 \text{ at some } T\le\lfloor E/2\rfloor W"),
 ('Outcomes.iteratedScheduleStep_reaches_profile', r'\text{all pairs scheduled, } n f_{\min}\le S,\ k\ge\lfloor E/2\rfloor\Rightarrow F^{(k)}_i\in\{q,q+1\},\ q=\lfloor S/n\rfloor,\ \#\{q+1\}=S\bmod n', r"\text{the same for the numbers held}"),
 ('Outcomes.iteratedScheduleStep_within_one_of_mean', r'\text{likewise } |nF^{(k)}_i-S|<n', r"\text{the same for the numbers held}"),
], 'B')

section('ffi', 'The rule on fixed-width words', r"""
\texttt{MachineWord} covers \texttt{UInt64}, \texttt{UInt32} and \texttt{USize}. The definitions here
are proved to give the numbers of the $\mathbb N$ formulas, and in Part~A to equal programs on bits.
Nothing here is a theorem about the C code.""", ['reg_route'], [
 ('FFI.effectiveTransfer_eq_unbounded', r't = \min(x\tsub c,\hg(x,y))', r'\texttt{toNat\_effectiveTransferBV}'),
 ('FFI.routeAidSpec_toNat_eq FFI.routeAidDonorSpec_toNat_eq', r"r^{\prime}=\max(c,(y+t)\tsub(e\tsub b)),\ \ d^{\prime}=x-t", r'\texttt{toNat\_routeAidBV}, \texttt{toNat\_routeAidDonorBV}'),
 ('FFI.routeAidSpec_floor', r"c\le r^{\prime}\ \text{(by definition)}", r"\val{\rg c}\le\val{\mathrm{bmax}(\rg c,\ \cdot)}"),
 ('FFI.routeAid_pair_total_lift FFI.routeAid_pair_total', r"e\le b\Rightarrow d^{\prime}+r^{\prime} = x+y+(c\tsub(y+t));\ \ c\le y\Rightarrow d^{\prime}+r^{\prime}=x+y", r"\text{floor }5:\ (3,0)\mapsto(3,5),\ \text{total } 3\mapsto 8"),
 ('FFI.guardToolCallSpec_iff FFI.guardToolCallSpec_eq_simple', r'\text{guard passes}\iff c+\delta\le f,\ h+e\le h_{\max}+\gamma,\ e\le\xi,\ s\le p,\ \text{and } h+e,\ b+s<2^{w}', r'\texttt{guardBV\_eq}'),
 ('FFI.routeShockStep_toNat', r'u\ne v:\ \ \text{one move with a shock on words} = \text{the same on } \mathbb N,\ \text{for every input}', r"\val{\rg F^{\prime}_k}=F^{\prime}_k"),
 ('FFI.routeStep_toNat FFI.routeSweep_toNat FFI.iter_routeSweep_toNat FFI.iter_routeSweep_eq', r'c\le F_i\ \forall i\Rightarrow\text{sweeps on words} = \text{sweeps on } \mathbb N', r"\val{\rg F^{(k)}_i}=F^{(k)}_i"),
 ('FFI.routeSweep_sumOver_toNat FFI.routeSweep_eq_self_iff FFI.routeSweep_reaches_balanced', r'c\le F_i\ \forall i:\ \text{total kept; unchanged on words}\iff\text{on }\mathbb N;\ \text{balanced from sweep }\lfloor E/2\rfloor\text{ on}', r"\textstyle\sum\val{\rg F_i} \text{ kept};\ \val{\rg F^{(k)}_u}\le\val{\rg F^{(k)}_v}+1"),
], 'B')

section('codec', 'Codec', r"""
Bytes as four base-$4$ digits (two bits each), and packets as lists of such words.""", ['codec'], [
 ('Codec.encodeNat_decodeNat Codec.decodeNat_encodeNat', r'\text{decode}\circ\text{encode} = n\bmod 4^{K}', r'\text{2-bit fields of a word}'),
 ('Codec.byte_quat_roundtrip Codec.quat_byte_roundtrip Codec.packet_roundtrip Codec.quat_packet_roundtrip', r'\text{decoding undoes encoding, and encoding undoes decoding}', r'\text{byte}\leftrightarrow(2,2,2,2)\text{-bit fields}'),
], 'B')

section('radix', 'The cheapest base', r"""
From \lean{Abstract.Radix}. Let $d$ digits in base $b$ cost $b\,d$, since each digit has to tell $b$
symbols apart. The rule is discussed in High-Speed Computing Devices (1950, Section 6-7); Hayes (2001)
states, without proof, that base 3 is best for all but finitely many sizes.""", [], [
 ('Abstract.cube_le_three_pow', r'b^3\le 3^b;\ \ 2^3 = 8\le 9 = 3^2', r'\text{three bits hold less than two ternary digits, at the same cost } 6'),
 ('Abstract.base_three_is_cheapest', r'65536 < M\le b^{d}\Rightarrow M\le 3^{t} \text{ for some } t \text{ with } 3t\le b\,d', r'\text{above } 2^{16} \text{ numbers, base } 2 \text{ is never cheaper than base } 3'),
 ('Abstract.last_exception', r'65536\le 2^{16};\ \ 65536\le 3^{t}\Rightarrow 32<3t', r'2^{16} \text{ numbers cost } 32 \text{ in base } 2 \text{ and } 33 \text{ in base } 3'),
], 'B')

section('design', 'Design formulas (Part IV)', r"""
Quantitative rules for builders, from \lean{Applications.Design}: an exact energy balance, a
lifetime bound on traffic, the least sanction, register sizing and the detection of a single
change. The companion primer \emph{Fair Flows} tests each by simulation.""", [], [
 ('Design.two_sq_le_dissipation Design.halving_dissipation', r'2t\le x-y\Rightarrow 2t^2\le 2t(x-y-t);\ \ t=\lfloor g/2\rfloor\Rightarrow 2t(g-t) = 2t^2+2t\,(g\bmod 2)',
  r'g\bmod 2 \text{ is the low bit of } g'),
 ('Design.sqSumOver_guardedShift_add_dissipation Design.sqSumOver_sweep_add_dissipation', r'Q(\text{after}) + D = Q(\text{before})', r'\text{same for } f=\val{\rg F}'),
 ('Design.excess_sweep_add_dissipation Design.excess_iter_add_epochDissipation', r'E_k + D_k = E_0;\ \ 24+392 = 416', r'\text{same for } f=\val{\rg F}'),
 ('Design.two_sweepTraffic_le Design.sweepVolume_le_sweepTraffic Design.two_epochTraffic_le_epochDissipation Design.epochVolume_le_epochTraffic Design.lifetime_traffic_le',
  r'2\sum t\le 2\sum t^2\le E_0\ \ \text{over any number of epochs};\ \ 2\cdot 196\le 416',
  r'\text{total register traffic bounded by } E_0(\val{\rg F})'),
 ('Design.minimal_sanction_deters Design.below_minimal_sanction_pays Design.strict_sanction_iff', r'P = S\tsub rB \Rightarrow \text{defecting pays no more};\ \ P < S\tsub rB \Rightarrow \text{it pays more};\ \ \text{less} \iff P \ge (S+1)\tsub rB\ \ (B>0)', r'\text{one multiply and one subtraction that stops at } 0'),
 ('Design.sumOver_lt_two_pow Design.register_total_lt', r'f_i<2^{w},\ n\le 2^{k}\Rightarrow S<2^{w+k}', r'\text{a } (w+k)\text{-bit accumulator holds the exact total}'),
 ('Design.regSum_ne_of_single_change', r'\text{one entry changes}\Rightarrow\text{the total changes mod } 2^{w}', r'\rg F_1\wplus\cdots\wplus\rg F_n \text{ differs whenever exactly one register does}'),
 ('Design.ex_running_balance Design.ex_minimal_sanction', r'D = 392,\ \sum t = 14,\ \sum t^2 = 196;\ \ P^{*} = (4,0,0,0)\ \text{for } r=0..3', r'\text{kernel-checked by evaluation}'),
], 'B')

section('relay', 'Covenant Relay (Part V)', r"""
Store-and-forward messaging with a bounded copy budget, from \lean{Applications.Relay}: a holder of
$x$ copies meeting a device with $y$ grants $\min(x\tsub 1,\hg(x,y))$ copies. A message starts
with $L$ copies at one of $n$ radios.""", [], [
 ('Relay.encounter_binary_spray Relay.encounter_wait', r'y=0\Rightarrow \text{give }\lfloor x/2\rfloor,\ \text{keep } x-\lfloor x/2\rfloor;\ \ x=1\Rightarrow\text{give } 0;\ \ 8\to(4,4)',
  r'\text{give } \rg x\shr 1\text{; a one-copy register is never decremented}'),
 ('Relay.copies_conserved', r'\textstyle\sum_i f_i = L\ \text{in any order of meetings}', r'\text{copy registers always total } L'),
 ('Relay.holders_keep_copies', r'f_i\ge 1\Rightarrow f_i\ge 1\ \text{after any meetings}', r'\text{a nonzero copy count never reaches } 0'),
 ('Relay.excess_fresh Relay.handoffs_le', r'E_0 = L^2-\lfloor L^2/n\rfloor;\ \ \#\text{hand-overs}\le\lfloor E_0/2\rfloor;\ \ L=8,n=4:\ 24', r'\text{the count of hand-overs is at most } E_0\shr 1'),
 ('Relay.handoffs_le_choose', r'\#\text{hand-overs}\le L(L-1)/2 \text{ for any number of radios};\ \ L=8:\ 28', r'L = 2^{k}:\ \text{the count of hand-overs fits in } 2k \text{ bits}'),
 ('Relay.left_out_for_good Relay.same_day_never_delivers', r'L < n \Rightarrow \text{some radio never gets a copy};\allowbreak\ \text{the same day of meetings may come back for ever}\allowbreak\ \text{without delivering}', r'\text{the state of the copy counts comes to rest, with a } 0 \text{ in it}'),
 ('Relay.halving_misses_soon', r'L\le 2^{k} \Rightarrow k+2 \text{ meetings of } k+3 \text{ radios can miss the addressee};\ \ L=8:\ 5 \text{ meetings}', r'\text{after } k \text{ halvings a count of } k+1 \text{ bits is down to } 1'),
 ('Relay.seqLt_of_lt Relay.seqLt_asymm', r'a<b,\ b-a<2^{w-1}\Rightarrow a \text{ precedes } b;\ \text{never both ways}', r'\rg a\ne\rg b\ \land\ \val{\rg b\wminus\rg a}<2^{w-1}\ \ (\text{serial-number arithmetic})'),
 ('Relay.ex_seq_wrap Relay.ex_spray', r'65535 \text{ precedes } 2 \text{ (16 bits)};\ \ 8\to(2,2,2,2)', r'\text{kernel-checked by evaluation}'),
], 'B')

section('timetable', 'What a relay can promise (Part V)', r"""
From \lean{Applications.Timetable}. A timetable is a list of meetings in time order; the message
starts at $a$ and is meant for $d$, and a rule decides who holds a copy after each meeting. These
theorems speak of any rule that sees the meetings so far and not those to come. They are theorems
about lists: no register version is proved.""", [], [
 ('Timetable.one_copy_iff', r'\text{some rule with one copy ends at } b \iff \text{a chain of meetings in time order leads from } a \text{ to } b', r'\text{with the timetable known, one stored copy is enough}'),
 ('Timetable.holds_of_reaches Timetable.mul_length_le_of_count Timetable.one_more_meeting_misses', r'\text{more devices could hold a copy than do} \Rightarrow \text{some next meeting is a miss}', r'\text{pigeonhole: more places than copies}'),
 ('Timetable.limited_copies_miss Timetable.small_group_misses_nobody', r'n\ge L+2:\ \text{every rule with } L \text{ copies misses on some } L+1 \text{ meetings};\ \ n\le L+1:\ \text{some rule never misses}', r'L = 2^{3}:\ \text{ten devices are too many for every rule, nine are not}'),
 ('Timetable.flood_misses_nobody Timetable.sure_rule_floods', r'\text{copying at every meeting reaches all who can be reached};\allowbreak\ \text{a rule that never misses } d\allowbreak\ \text{does the same until } d \text{ can be reached}', r'\text{one bit for each device: has it a copy?}'),
 ('Timetable.dice_chance_iff', r'L\le k+1:\ \text{at least } m \text{ of } N \text{ falls reach } d,\ \text{whichever of the } k+1 \text{ meets it} \iff m\,(k+1)\le L\,N', r'\text{a comparison of two products}'),
 ('Timetable.ex_order_matters', r'0\to 1,\ 1\to 2 \text{ reaches } 2;\ \ 1\to 2,\ 0\to 1 \text{ does not}', r'\text{kernel-checked by evaluation}'),
], 'B')

section('system', 'Rules for the kernel, messenger and witness (Part VI)', r"""
The software in \texttt{system/} is ordinary code. These theorems, from \lean{Applications.System},
are about the rules it follows. Nothing here is proved about the code itself; its tests check it on examples.""", [], [
 ('System.rebalance_conserves', r'\textstyle\sum_i \text{credits}_i \text{ unchanged by rebalancing}', r'\text{the kernel asserts the credit total every epoch}'),
 ('System.rebalance_floor', r'\text{credits}_i\ge c \Rightarrow \text{still}\ge c \text{ after rebalancing, whatever the others hold}', r'\text{no account is taken below the floor}'),
 ('System.rebalance_fair System.rebalance_no_starvation', r'\text{complete schedule, } n\,c\le S,\ \lfloor E/2\rfloor \text{ passes or more}\Rightarrow \text{every account has }\lfloor S/n\rfloor \text{ or } \lfloor S/n\rfloor+1,\ S\bmod n \text{ of them the larger};\ \ n\le S\Rightarrow\text{at least } 1', r'\text{quotient and remainder of one division give the end state}'),
 ('System.grant_keeps_one System.grant_le_half_gap', r't\le x-1,\ \ 2t\le x-y', r'\text{two unsigned comparisons, among others, that the witness makes on every grant}'),
 ('System.ex_rebalance', r'(9,0,0)\to(3,3,3)\ \text{in two passes}', r'\text{kernel-checked by evaluation}'),
], 'B')

section('parallel', 'Parallel moves (Part VII)', r"""
From \lean{Applications.Parallel}: if no two pairs of a schedule share a holder, all of them may
move at once, or one after another in any order, with the same result.""", [], [
 ('Parallel.shiftAmount_congr', r't \text{ depends only on } f_u \text{ and } f_v', r'\text{the amount reads two registers only}'),
 ('Parallel.guardedShift_comm Parallel.sweep_swap', r'\{u,v\}\cap\{a,b\}=\emptyset \Rightarrow T_{ab}T_{uv}f = T_{uv}T_{ab}f,\ \text{anywhere in a schedule}', r'\text{two updates of different registers may change places}'),
 ('Parallel.sweep_eq_allAtOnce Parallel.sweep_perm_of_apart', r'\text{pairs disjoint}\Rightarrow \text{all moves at once, computed from the same } f, \text{ give the sweep, in any order}', r'\text{read all registers first, then write all}'),
 ('Parallel.ex_parallel', r'\text{both orders give } (26,26,11,11)', r'\text{kernel-checked by evaluation}'),
], 'B')

section('commons', 'Commons: lossy transfers and protected accounts (Part VIII)', r"""
From \lean{Applications.Commons}: what still holds when a line loses part of what is sent, how much
can be sent in all, and why a sweep does not lower an account that never gives. The toolkit in \texttt{commons/} is tested against these.""", [], [
 ('Commons.lossy_ledger Commons.lossy_total_le', r'S(\text{after}) + \text{lost} = S(\text{before});\ \ 26+24+2 = 40+12', r'\text{a loss register makes the checksum exact again}'),
 ('Commons.lossy_floor Commons.lossyRun_floor', r'f_i\ge c \Rightarrow \text{still}\ge c \text{ after any lossy moves}', r'\text{no account is taken below the floor}'),
 ('Commons.lossy_pair_descent', r'2t\le x-y,\ d\le t \Rightarrow (x-t)^2+(y+d)^2+2t^2 \le x^2+y^2', NUM),
 ('Commons.pairMax_lossyShift Commons.lossySent_le_above', r'\text{all that is ever sent} \le n\textstyle\sum_i (f_i\tsub c),\ \text{in any order, with any losses}', r'\text{a bound on the total sent, before the first move}'),
 ('Commons.busyRounds_le_above', r'\text{at most } n\textstyle\sum_i (f_i\tsub c) \text{ rounds ever send anything, whatever is lost}', r'\text{a counter of the rounds that send never exceeds this number}'),
 ('Commons.lossy_rounds_settle Commons.lossy_rest_is_for_good', r'\text{some round } k\le n\textstyle\sum_i (f_i\tsub c) \text{ sends nothing; with the same lines each round, nothing moves after it}', r'\text{a loop with this many rounds ends at rest}'),
 ('Commons.guardedShift_ge_of_ne Commons.protected_never_decreases', r'\text{never a giver}\Rightarrow\text{not lowered by the sweep}', r'\text{a register no move subtracts from only grows}'),
 ('Commons.ex_lossy_settles', r'\text{a line that delivers nothing: } (40,12)\to(13,12)', r'\text{kernel-checked by evaluation}'),
 ('Commons.ex_lossy', r'14 \text{ sent, } 12 \text{ delivered: } (40,12)\to(26,24),\ 2 \text{ lost}', r'\text{kernel-checked by evaluation}'),
], 'B')

section('reserve', 'Reserve: who pays for the floor (Part IX)', r"""
From \lean{Applications.Reserve}: what brings accounts to the floor $c$ that start below it. If every
pair may share, sweeps do so exactly when the total is at least $n\,c$
(\texttt{sweep\_reaches\_floor\_iff}). If nobody is to give anything up, the price is the shortfall
$D = \sum (c \tsub f_i)$. A levy asks those above the floor for a share of what they hold above it,
$E = \sum (f_i \tsub c)$ in all; an outside backstop pays the rest.""", [], [
 ('Reserve.short_total_leaves_someone_below Reserve.exists_lt_of_sumOver_lt', r'S < n\,c \Rightarrow \exists i,\ f_i < c', r'\text{no rearrangement of registers creates the missing amount}'),
 ('Reserve.ex_sharing', r'c=10:\ (40,3,12)\to(22,21,12)\ \text{in one move}', r'\text{kernel-checked by evaluation}'),
 ('Reserve.topUp_floor Reserve.topUp_ge Reserve.topUp_of_le', r'f_i + (c \tsub f_i) \ge c,\ \ge f_i;\ \ (40,3,12)\to(40,10,12)', r'\text{each register receives only what it lacks}'),
 ('Reserve.topUp_ledger Reserve.funded_conserves Reserve.shortfall_eq_zero', r'S(\text{after}) = S(\text{before}) + \text{shortfall};\ \ 62 = 55 + 7', r'\text{the reserve register is debited by exactly the shortfall}'),
 ('Reserve.shortfall_least Reserve.short_reserve_leaves_someone_below', r'g \ge f,\ g \ge c \Rightarrow S(g) \ge S(f) + \text{shortfall}', r'\text{a reserve below the shortfall leaves a register below } c'),
 ('Reserve.topUp_then_sweep_floor', r'\text{after the top-up, every sweep keeps } f \ge c', r'\text{no later sweep takes an account below } c'),
 ('Reserve.sumOver_mul_right Reserve.sumOver_div_le', r'\textstyle\sum \lfloor g_i/E \rfloor \le \lfloor \sum g_i / E \rfloor', r'\text{division register by register never gives more than one division of the sum}'),
 ('Reserve.levy_le_excess Reserve.levy_total_le Reserve.levy_total_ge Reserve.levy_total_of_short', r'\ell_i = \lfloor (f_i \tsub c)\, m / E \rfloor \le f_i \tsub c;\ \ m - (p \tsub 1) \le \textstyle\sum \ell_i \le m = \min(D, E),\ p \text{ payers};\ \ E \le D \Rightarrow \sum \ell_i = E', r'\text{one multiply, with twice the width, and one divide per register}'),
 ('Reserve.fund_floor Reserve.fund_ledger', r'S(\text{after}) = S(\text{before}) + \text{backstop draw};\ \ 56 = 55 + 1', r'\text{the backstop register is debited by exactly the draw}'),
 ('Reserve.backstopDraw_le Reserve.backstopDraw_of_short', r'\text{draw} \le (D \tsub E) + (p \tsub 1);\ \ E \le D \Rightarrow \text{draw} = D - E', r'\text{the gap of the group, plus rounding}'),
 ('Reserve.ex_rounding', r'(4,4,4,4,0),\ c=3:\ \text{levy } (0,0,0,0,0),\ \text{backstop } 3', r'\text{kernel-checked by evaluation}'),
 ('Reserve.backstop_lasts Reserve.backstop_runs_out', r'k\,d \le R \Rightarrow \textstyle\sum \text{draws} \le R;\ \ R < k\,d \Rightarrow R < \sum \text{draws}', r'\text{sizing the backstop register for } k \text{ rounds}'),
 ('Reserve.fund_of_floor Reserve.backstopDraw_fund', r'f \ge c \Rightarrow \text{fund}(f) = f;\ \ \text{draw}(\text{fund}(f)) = 0', r'\text{a second pass with no new input changes no register}'),
 ('Reserve.backstop_covers_rounds Reserve.backstop_covers_rounds_of_not_short', r'D_t \tsub E_t \le g \Rightarrow \textstyle\sum_t \text{draw}_t \le k\,(g + n)', r'\text{backstop register sized for } k \text{ rounds of } n \text{ accounts}'),
 ('Reserve.total_add_shortfall Reserve.self_sufficient_iff', r'S + D = n\,c + E;\ \ D \le E \iff n\,c \le S;\ \ 55 + 7 = 30 + 32', r'\text{one comparison of the checksum with } n\,c \text{ decides it}'),
 ('Reserve.backstopDraw_le_of_total Reserve.backstopDraw_of_short_total', r'n\,c \le S \Rightarrow \text{draw} \le p \tsub 1;\ \ S \le n\,c \Rightarrow \text{draw} = n\,c - S', r'\text{the backstop supplies what the total lacks, or rounding}'),
 ('Reserve.fund_then_sweep_floor Reserve.fund_then_sweep_total', r'S(\text{funded, then shared}) = S(\text{before}) + \text{draw};\ \ f \ge c \text{ throughout}', r'\text{funding followed by any sweep: one debit, no register below } c'),
 ('Reserve.spread_ge Reserve.spread_self Reserve.spread_floor Reserve.spread_le', r'g_k = \max(f_k, f_i):\ \ g_k \ge f_k,\ g_i = f_i;\ \ f_i \ge c \Rightarrow g_k \ge c', r'\text{a copy overwrites the smaller register; the source register is unchanged}'),
 ('Reserve.spread_floor_iff Reserve.spread_total_ge', r'\text{copying from one holder reaches the floor} \iff \exists i,\ f_i \ge c;\ \ S(g) \ge S(f)', r'\text{copying needs no debit: the checksum only grows}'),
 ('Reserve.ex_spread', r'(40,3,12) \to (40,40,40):\ 55 \to 120', r'\text{kernel-checked by evaluation}'),
 ('Reserve.shortfall_mono Reserve.shortfall_zero Reserve.kept_of_le Reserve.kept_floor_le', r'c \le c^\prime \Rightarrow D(c) \le D(c^\prime);\ \ D(0) = 0;\ \ D(c) \le r \Rightarrow c \le f_i + r', r'\text{the price of a floor is a non-decreasing counter of the floor}'),
 ('Reserve.largestFloor_le Reserve.largestFloor_kept Reserve.largestFloor_greatest', r'c^\ast = \max\{c \le B : D(c) \le r\}:\ \ c^\ast \le B,\ D(c^\ast) \le r', r'\text{a countdown from the bound stops at the first floor the reserve covers}'),
 ('Reserve.largest_kept_floor Reserve.next_floor_breaks', r'D(c^\ast) \le r < D(c^\ast + 1);\ \ D(c) \le r \Rightarrow c \le c^\ast', r'\text{one more unit of floor overflows the reserve register}'),
 ('Reserve.ex_largest_floor', r'(40,3,12),\ r=5:\ c^\ast = 8,\ D(8)=5,\ D(9)=6;\ \ \text{with the levy } 5 \text{ keep } c=20', r'\text{kernel-checked by evaluation}'),
 ('Reserve.ex_levy', r'(40,3,12),\ c=10:\ \text{levy } (6,0,0),\ \text{backstop } 1,\ \to (34,10,12)', r'\text{kernel-checked by evaluation}'),
 ('Reserve.ex_reserve', r'\text{floor } 10,\ (40,3,12):\ \text{shortfall } 7,\ \text{reserve } 20 \to 13', r'\text{kernel-checked by evaluation}'),
], 'B')

section('sandpile', 'Sandpile: a pile settles one way (Part X)', r"""
From \lean{Applications.Sandpile} and \lean{Applications.SandpileGraph}. A cell of an $N\times N$
grid that holds four or more grains may topple: it loses four, each neighbour on the grid gains
one, and grains sent over the edge are gone. Below, $z$ is a pile, $z^\prime$ is what a legal run
of $T$ topples makes of it, $k_v$ is how often cell $v$ topples in the run, and $w\sim v$ means
that $w$ and $v$ share an edge. $G$ is the number of grains of $z$, and $\Psi(z)$ counts each
grain with the weight $r\,(N+1-r)+c\,(N+1-c)$ of its cell. The theorems named \lean{Graph} say the
same of chips on any graph. These are theorems about whole numbers: no register version is proved,
and the base-2 lines only say what follows about sizes and programs. The mathematics is known (Dhar
1990; Bj\"orner, Lov\'asz and Shor 1991; Gabrielov 1994; Fey, Levine and Peres 2010), and Bou-Rabee's
\texttt{laplacian-growth-lean} has machine-checked proofs in greater generality.""", [], [
 ('Sandpile.run_ledger', r'z^\prime_v + 4\,k_v = z_v + \textstyle\sum_{w\sim v} k_w', r'z^\prime_v = z_v + \textstyle\sum_{w\sim v} k_w - (k_v \ll 2)\ \ (\text{in whole numbers})'),
 ('Sandpile.potential_ledger Sandpile.length_le_potential Sandpile.legal_run_length_le', r'\Psi(z^\prime) + 4\,T + (\text{extra for topples at the edge}) = \Psi(z);\ \ 4\,T \le \Psi(z);\ \ 8\,T \le G\,(N+1)^2', r'G = 2^{20},\ N+1 = 2^{10}:\ T \le 2^{37}, \text{ so } 38 \text{ bits hold the number of topples}'),
 ('Sandpile.grain_ledger Sandpile.cell_le_start', r'\textstyle\sum_v z^\prime_v + \text{grains over the edge} = \sum_v z_v = G;\ \ z^\prime_v \le G', r'G < 2^{w} \Rightarrow \text{every cell stays below } 2^{w} \text{ during the run}'),
 ('Sandpile.run_eq_of_count Sandpile.Graph.run_eq_of_count', r'\text{two legal runs from } z \text{ with the same } k_v \text{ for every } v \text{ end in the same } z^\prime', r'\text{the end can be computed from the counters, without the order}'),
 ('Sandpile.least_action Sandpile.least_action_forced Sandpile.Graph.least_action', r'z_v + \textstyle\sum_{w\sim v} u_w < 4\,u_v + 4 \text{ for every } v \Rightarrow k_v \le u_v \text{ for every } v', r'\text{one pass over the cells checks the condition; no counter then passes } u'),
 ('Sandpile.stabilization_unique Sandpile.settles_to_stabilize Sandpile.Graph.stabilization_unique', r'\text{two legal runs that settle } z:\ k_v = k^\prime_v \text{ for every } v,\ \text{and both end at stabilize}(z)', r'\text{a program may visit the cells in any order; the result is the same}'),
 ('Sandpile.stabilize_sound', r'\text{stabilize}(z)_v < 4 \text{ for every } v,\ \text{and a legal run leads there}', r'\text{a loop of at most } \lfloor\Psi(z)/4\rfloor \text{ rounds; two bits then hold a cell}'),
 ('Sandpile.legal_add Sandpile.stabilize_add Sandpile.drops_comm', r'S(S(x)+y) = S(x+y);\ \ S(S(z+a)+b) = S(S(z+b)+a) \quad (S = \text{stabilize})', r'\text{grains may be processed as they arrive, in any order}'),
], 'B')

section('burning', 'Sandpile: the burning test (Part X)', r"""
From \lean{Applications.SandpileRecurrence}. The sandpile Markov chain drops a grain on some cell
and lets the pile settle. A stable pile is recurrent if the chain can return to it from wherever
it can go. Dhar's test adds $\beta_v$ grains to each cell $v$, one for each side of the cell on
the edge of the grid, and lets the pile settle; $z$ passes if it comes back. $S$ is
\lean{stabilize}, all grains lie on the grid, and again no register version is proved. The test
is Dhar's (1990); that the piles which pass are recurrent was shown by Majumdar and Dhar (1992). Holroyd,
Levine, M\'esz\'aros, Peres, Propp and Wilson (2008) prove both directions, and that every vertex
fires exactly once, for Eulerian directed graphs with a sink.""", [], [
 ('Sandpile.burning_iff_recurrent Sandpile.burning_iff_reached_from_all', r'S(z+\beta) = z \iff z \text{ is recurrent} \iff \text{the chain reaches } z \text{ from every stable pile}', r'\text{one settling, instead of a search through up to } 4^{N^2} \text{ stable piles}'),
 ('Sandpile.passes_iff_once', r'S(z+\beta) = z \iff k_v = 1 \text{ for every } v', r'\text{one bit for each cell records whether it has toppled}'),
 ('Sandpile.full_passes Sandpile.passes_add Sandpile.passes_of_le', r'z \equiv 3 \text{ passes};\ \ z \text{ passes} \Rightarrow S(z+w) \text{ passes};\ \ z \le y \le 3 \Rightarrow y \text{ passes}', r'\num{3}{10} = \num{11}{2}:\ \text{the full pile has both bits of every cell set}'),
 ('Sandpile.chain_iff', r'a \text{ stable}:\ \ \text{the chain leads from } a \text{ to } b \iff b = S(a+w) \text{ for some grains } w', r'\text{one settling does the work of one settling for each grain}'),
 ('Sandpile.settles_at_passing', r'b_v + \textstyle\sum_{w\sim v} u_w = z_v + 4\,u_v \text{ for every } v,\ z \text{ passes} \Rightarrow S(b) = z', r'\text{the numbers } u \text{ need not come from a legal run}'),
 ('Sandpile.burnTest_iff', r'\text{burnTest}(z) = \text{true} \iff z \text{ is recurrent};\ \ 192 \text{ of } 256 \text{ stable piles for } N = 2', r'\text{a Boolean program: one settling, then } N^2 \text{ comparisons}'),
], 'B')

section('return', 'Sandpile: getting the same pile back (Part X)', r"""
From \lean{Applications.SandpileReturn}. Add $w$ to a pile $z$ on an $N\times N$ grid and topple cells
by a legal run; $\beta$ is one grain for each side of a cell on the edge of the grid. No register
version is proved. We did not find these statements elsewhere; they are a short step from Lemmas 2.17
and 4.1 of Holroyd, Levine, M\'esz\'aros, Peres, Propp and Wilson (2008).""", [], [
 ('Sandpile.returns_gain', r'z \text{ is back on the grid} \Rightarrow |w| = 0 \text{ or } |w| \ge 4N', r'N = 2^{k}:\ |w| = 0 \text{ or } |w| \ge 2^{k+2}'),
 ('Sandpile.one_grain_never_returns Sandpile.stabilize_add_grain_ne', r'S(z + \text{one grain}) \ne z', r'\text{an update by one grain always changes some cell}'),
 ('Sandpile.totalGrains_edgeGrains Sandpile.full_returns', r'z\equiv 3:\ S(z+\beta) = z,\ |\beta| = 4N', r'\num{3}{10} = \num{11}{2}:\ \text{both bits of every cell set}'),
], 'B')
