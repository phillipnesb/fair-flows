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
below is proved once, for an arbitrary base $b\ge 2$, and specialised to $b=10$ and $b=2$.""",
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
 ('Numerals.lt_pow_length Numerals.lt_two_pow_binary_length',
  r'n < 10^{\#\text{digits}(n)}',
  r'n < 2^{\#\text{bits}(n)}\ \ (\text{the bit length is enough})'),
 ('Numerals.decimal_eq_binary',
  r'\num{\mathrm{dec}(n)}{10} = \num{\mathrm{bin}(n)}{2}',
  r'\text{same number, two spellings}'),
 ('Numerals.valueOf_digitsOf_ofDigits',
  r'\text{last } K \text{ digits of } n = n \bmod 10^{K}',
  r'\text{low } K \text{ bits of } n = n \bmod 2^{K} = n \mathbin{\&} (2^{K}-1)'),
], 'A')

section('columns', 'Column arithmetic: pencil in base 10, circuits in base 2', r"""
The protocol needs addition, truncated subtraction $x\tsub y=\max(x-y,0)$, comparison, halving,
$\hg(x,y)=\lfloor(x-y)/2\rfloor$ if $y+2\le x$ (else $0$) and the transfer
$t=\min(x\tsub c,\hg(x,y))$. Here each is done digit by digit, right to left, with carries and
borrows---the school algorithms in base $10$ and ripple-carry circuits in base $2$. One proof
covers both. Written order (most significant first) and column order (units first) are related by
reversal.""",
['columns_add', 'columns_tsub', 'columns_lt', 'columns_halve', 'columns_transfer', 'columns_wrap',
 'columns_shortdiv_binary', 'full_adder'], [
 ('Columns.ofDigits_eq_valueLE_reverse Columns.valueLE_eq_ofDigits_reverse Columns.valueLE_headD_tail Columns.valueLE_append_digit',
  r'\num{d_{k-1}\dots d_0}{10} = d_0 + 10\,(d_1 + 10\,(d_2+\cdots))',
  r'\text{bit } i \text{ has weight } 2^{i}\text{, read from the right}'),
 ('Columns.valueLE_lt',
  r'n\text{ columns of digits}\le 9 \Rightarrow \text{value} < 10^{n}',
  r'n\text{-bit word} < 2^{n}'),
 ('Columns.addColumns_spec',
  r'Z + 10^{n}\,c_{\mathrm{out}} = c_{\mathrm{in}} + X + Y',
  r'Z + 2^{n}\,c_{\mathrm{out}} = c_{\mathrm{in}} + X + Y\ \ (\text{ripple-carry adder})'),
 ('Columns.addColumns_carry_le',
  r'\text{digits}\le 9,\ c_{\mathrm{in}}\le 1 \Rightarrow \text{every carry}\le 1',
  r'\text{every carry is one bit}'),
 ('Columns.ofDigits_add Columns.add_valid',
  r'\text{column sum of } X, Y = X+Y\ \ (\text{a valid numeral})',
  r'\text{adder output (with carry-out bit)} = X+Y'),
 ('Columns.scale Columns.scale\'',
  r'A+B+k=C+D \Rightarrow 10A+10B+10k = 10C+10D',
  r'\text{the same with factor } 2 \text{ (one place left)}'),
 ('Columns.subColumns_spec',
  r'Z + Y + \beta_{\mathrm{in}} = X + 10^{n}\,\beta_{\mathrm{out}}',
  r'Z + Y + \beta_{\mathrm{in}} = X + 2^{n}\,\beta_{\mathrm{out}}\ \ (\text{ripple-borrow subtractor})'),
 ('Columns.subColumns_borrow_iff Columns.lt_iff',
  r'\beta_{\mathrm{out}} = 1 \iff X < Y',
  r'\text{borrow (carry) flag of } X-Y \text{ is the unsigned test } X <_u Y'),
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
  r'\text{halving by hand (short division by } 2)',
  r'(\beta_{k-1}\dots\beta_0)/2 = (r_0\,\beta_{k-1}\dots\beta_1),\ \text{rem } \beta_0\ \ (x\shr 1)'),
 ('Columns.ofDigits_halve Columns.halve_valid',
  r'\text{short division by } 2 \text{ gives } \lfloor X/2\rfloor',
  r'\lfloor X/2\rfloor = X\shr 1'),
 ('Columns.ofDigits_minNum Columns.minNum_valid',
  r'\min(X,Y)\ \text{by one comparison}',
  r'\min(X,Y) = (Y<_u X)\ ?\ Y : X'),
 ('Columns.ofDigits_halfGap Columns.halfGap_valid',
  r'\hg(X,Y)\ \text{by hand: subtract, compare with } 2,\ \text{halve}',
  r'\hg(X,Y) = (X\tsub Y <_u 2)\ ?\ 0 : (X\tsub Y)\shr 1'),
 ('Columns.ofDigits_transfer Columns.ofDigits_transfer_eq_shiftAmount',
  r't = \min(X\tsub C,\ \hg(X,Y))\ \text{computed with pencil and paper}',
  r't\ \text{computed by a subtract/compare/shift circuit, for every width}'),
 ('Columns.column_eq_fullAdder',
  r"x+y+c = s + 2\cdot c^{\prime},\ \ x,y,c\in\{0,1\}",
  r"s = x\oplus y\oplus c,\ \ c^{\prime} = xy \lor c(x\oplus y)"),
 ('Columns.headD_lt Columns.valid_tail Columns.valid_reverse Columns.length_tail_le Columns.eq_nil_of_length_le_zero Columns.addColumns_length Columns.addColumns_valid Columns.subColumns_length Columns.subColumns_borrow_le Columns.subColumns_valid Columns.zero_or_one Columns.shortDiv_length',
  r'\text{bookkeeping: every written digit is }0\dots 9;\ n\text{ columns in, } n\text{ digits out; borrows are } 0/1',
  r'\text{bits stay bits; word length is preserved}'),
], 'A')

section('registers', 'Registers: $w$-bit machine arithmetic', r"""
A register holds a word $\rg{x}\in\{0,1\}^w$ with value $\val{\rg x}\in[0,2^w)$. The hardware operations
wrap around: $\rg x\wplus\rg y$ has value $(\val{\rg x}+\val{\rg y})\bmod 2^w$, and
$\rg x\wminus\rg y$ has value $(2^w-\val{\rg y}+\val{\rg x})\bmod 2^w$. The theorems show that the
protocol, written with these operations exactly as \texttt{ccp.c} does, never wraps: every register
result equals the $\mathbb N$ formula, for \emph{every} width $w$. Identities built from $+,-,\times$
even survive overflow (they hold modulo $2^w$).""",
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
 ('Machine.toNat_halfGapBV', r'\hg(x,y)',
  r'\val{(\rg 2\leu\rg x \land \rg y\leu\rg x\wminus\rg 2)\ ?\ (\rg x\wminus\rg y)\shr 1 : \rg 0} = \hg(\val{\rg x},\val{\rg y})'),
 ('Machine.toNat_shiftAmountBV Machine.shiftAmountBV_add_lt',
  r't = \min(x\tsub c,\hg(x,y)),\ \ y+t<2^{w}',
  r'\val{\mathrm{bmin}(\rg x\tsub\rg c,\hg(\rg x,\rg y))} = t;\ \ \val{\rg y}+t \text{ fits in } w \text{ bits}'),
 ('Machine.toNat_effectiveTransferBV', r'\min(t,\ (2^{w}-1)-y) = t',
  r'\text{the headroom cap in \texttt{ccp.c} never binds}'),
 ('Machine.toNat_routeAidBV', r"r^{\prime} = \max(c,\ y+t \tsub (s\tsub\gamma))",
  r'\val{\mathrm{bmax}(\rg c,\ (\rg y\wplus\rg t)\tsub(\rg s\tsub\rg\gamma))} = \max(c,\ y+t\tsub(s\tsub\gamma))'),
 ('Machine.toNat_routeAidDonorBV', r"d^{\prime} = x - t", r'\val{\rg x\wminus\rg t} = \val{\rg x}-t'),
 ('Machine.guardBV_eq', r'\text{the guard’s eight inequalities on } \mathbb N',
  r'\text{the same eight tests with unsigned compares and overflow-free sums}'),
 ('Machine.routeAidSpec_toBitVec_64 Machine.routeAidDonorSpec_toBitVec_64 Machine.guardToolCallSpec_eq_guardBV_64 Machine.routeAidSpec_toBitVec_32 Machine.ccpRouteAid_toBitVec Machine.ccpRouteAidDonor_toBitVec',
  r'\text{the specifications are the formulas above}',
  r'\text{\texttt{UInt64}, \texttt{UInt32}, \texttt{USize} and the C entry points} = \text{the bit-level programs}'),
 ('Machine.toNat_guardedShiftBV Machine.toNat_sweepBV Machine.toNat_iter_sweepBV',
  r'T^{c}_{uv}f,\ \Sw{P}f,\ \Sw{P}^{k}f',
  r'\val{\Swr{P}\rg F} = \Sw{P}\val{\rg F},\ \ \val{(\Swr{P})^{k}\rg F} = \Sw{P}^{k}\val{\rg F}\ \ (\text{no overflow, ever})'),
 ('Machine.sumOver_sweepBV', r'S(\Sw{P}f) = S(f)', r'\textstyle\sum_i \val{(\Swr{P}\rg F)_i} = \sum_i\val{\rg F_i}'),
 ('Machine.sweepBV_eq_self_iff', r'\Sw{P}f = f \iff \forall (u,v)\in P:\ f_u\le f_v+1',
  r'\Swr{P}\rg F = \rg F \iff \forall (u,v)\in P:\ \val{\rg F_u}\le\val{\rg F_v}+1'),
 ('Machine.sweepBV_stabilises', r'\exists k\le\lfloor E(f)/2\rfloor:\ \Sw{P}(\Sw{P}^{k}f)=\Sw{P}^{k}f',
  r'\exists k\le\lfloor E(\val{\rg F})/2\rfloor:\ \Swr{P}\text{ fixes }(\Swr{P})^{k}\rg F'),
 ('Machine.toNat_reg Machine.reg_add Machine.reg_mul Machine.reg_sub Machine.reg_toNat',
  r'n\mapsto n\bmod 2^{w}\ \text{respects } +,\ \times,\ \text{and } - \text{ without borrow}',
  r'\rg{[a+b]} = \rg{[a]}\wplus\rg{[b]},\ \rg{[ab]} = \rg{[a]}\wtimes\rg{[b]},\ \rg{[\val{\rg x}]} = \rg x'),
 ('Machine.sq_shift_identity_reg', r'(x-d)^2+(y+d)^2+2d(x-y-2d)+2d^2 = x^2+y^2',
  r'\text{same identity with } \wplus,\wminus,\wtimes\text{: holds mod } 2^{w} \text{ even when squares overflow}'),
 ('Machine.bracket_eq_reg', r'x\in\{q,q+1\}\Rightarrow (2q+1)x = x^2+q(q+1)', r'\text{same, mod } 2^{w}'),
 ('Machine.toNat_gapBV Machine.reg_gap', r'|x-y|', r'\val{(\rg y\leu\rg x)\,?\,\rg x\wminus\rg y:\rg y\wminus\rg x} = |\val{\rg x}-\val{\rg y}|'),
 ('Machine.parallelogram_reg', r'2(x+y)^2+2|x-y|^2 = (2x)^2+(2y)^2', r'\text{same, mod } 2^{w}\text{, for all registers}'),
 ('Machine.pair_total_reg', r"d^{\prime} + r^{\prime} = x+y", r"\rg{d}^{\prime}\wplus\rg{r}^{\prime} = \rg x\wplus\rg y"),
 ('Machine.regSum_eq_reg Machine.regSum_sweepBV', r'\text{total } S(f) \text{ is conserved}',
  r'\text{checksum } \rg F_1\wplus\cdots\wplus\rg F_n = S(\val{\rg F})\bmod 2^{w}\ \text{is conserved by } \Swr{P}'),
], 'A')

# =============================================================================================
# Part B — the library read in base 10 and base 2
# =============================================================================================
REG = r'\ \text{with } f=\val{\rg F},\ \Sw{P}\text{ run as }\Swr{P}'

section('algebra', 'Algebra', r"""
Sums are left folds $x_1+\dots+x_n$ in an ordered commutative monoid. On a machine the same folds
are accumulator loops; on $w$-bit words they are exact modulo $2^w$.""", [], [
 ('Algebra.foldSum_perm', r'\text{reordering the terms does not change a sum}', r'\text{accumulator loop order is irrelevant (also mod } 2^{w})'),
 ('Algebra.foldSum_append', r'\textstyle\sum(xs\mathbin{+\!\!+}ys) = \sum xs + \sum ys', r'\text{split a loop into two passes}'),
 ("if_pos' if_neg'", r'\text{a decided condition selects its branch}', r'\text{a branch on a computed flag}'),
], 'B')

section('quadratic', 'Quadratic identities', r"""
The energy arguments rest on a few identities and inequalities about squares.""", ['reg_sqshift'], [
 ('Abstract.bracket_eq', r'x\in\{q,q+1\}\Rightarrow(2q+1)x = x^2+q(q+1);\ \ \text{e.g. } 9\cdot 5 = 25+20', r'\text{mod } 2^{w}: \texttt{bracket\_eq\_reg}'),
 ('Abstract.bracket_le', r'(2q+1)x\le x^2+q(q+1)', r'\text{in } 2w\text{-bit arithmetic (products of } w\text{-bit values fit)}'),
 ('Abstract.sq_shift_identity', r'2d\le x-y\Rightarrow (x-d)^2+(y+d)^2+2d(x-y-2d)+2d^2 = x^2+y^2;\ \ 100+64+12+18 = 194 = 169+25',
  r'\text{mod } 2^{w}: \texttt{sq\_shift\_identity\_reg}'),
 ('Abstract.sq_shift_lt', r'0<d,\ 2d\le x-y \Rightarrow (x-d)^2+(y+d)^2 < x^2+y^2', r'\text{in } 2w\text{-bit arithmetic}'),
 ('Abstract.two_mul_le_sq_add_sq', r'2ay\le y^2+a^2;\ \ 42\le 58', r'\text{in } 2w\text{-bit arithmetic}'),
], 'B')

section('iteration', 'Iteration and termination', r"""
$T^k$ is $T$ applied $k$ times. A natural-number potential that falls at every non-fixed step
bounds the number of steps; on a machine this is a loop bound.""", [], [
 ('Abstract.iter_conserves', r'W(Tx)=W(x)\Rightarrow W(T^{k}x)=W(x)', r'\text{a loop invariant}'),
 ('Abstract.iter_antitone', r'V(Tx)\le V(x)\Rightarrow V(T^{k}x)\le V(x)', r'\text{a non-increasing loop variant}'),
 ('Abstract.iter_preserves', r'Q(x)\Rightarrow Q(Tx)\ \text{gives}\ Q(T^{k}x)', r'\text{an inductive invariant}'),
 ('Abstract.exists_stall', r'g\ \text{monotone},\ g(n)<g(0)+n\Rightarrow\exists j<n:\ g(j+1)=g(j)', r'\text{pigeonhole on a counter}'),
 ('Abstract.stabilises_within_potential', r'V \text{ strictly falls or } Tx=x,\ V(x)\le n \Rightarrow \exists k\le n \text{ fixed}', r'\text{loop exits within } n \text{ iterations}'),
 ('Abstract.stabilises_with_drop', r'\text{drop}\ge m,\ V(x)<m(n+1)\Rightarrow\exists k\le n \text{ fixed}', r'\text{iterations}\le \lfloor V/m\rfloor'),
 ('Abstract.stabilises_within_half', r'\text{drop}\ge 2\Rightarrow\exists k\le\lfloor V(x)/2\rfloor \text{ fixed}', r'\text{iterations}\le V\shr 1'),
], 'B')

section('sums', 'Totals and potentials', r"""
For a state $f$ on agents $L$ ($n=|L|$): total $S(f)=\sum f_i$, quadratic potential
$Q(f)=\sum f_i^2$, and excess $E(f)=Q(f)-\lfloor S(f)^2/n\rfloor$, which is $0$ for a perfectly
level state.""", ['run_sums'], [
 ('Abstract.sumOver_le', r'f_i\le g_i\ \forall i \Rightarrow S(f)\le S(g)', r"\val{\rg F_i}\le\val{\rg G_i}\ \forall i\Rightarrow \textstyle\sum\val{\rg F_i}\le\sum\val{\rg G_i}"),
 ('Abstract.sumOver_indicator', r'S(c\cdot\mathbf 1_i) = c', r'\text{one nonzero register}'),
 ('Abstract.sumOver_update_one Abstract.sumOver_update_two', r'\text{changing one (two) entries changes } S \text{ by the difference}', r'\text{incremental checksum update}'),
 ('Abstract.sq_sumOver_le Abstract.sq_sumOver_div_le', r'S^2\le n\,Q;\ \ \lfloor S^2/n\rfloor\le Q\ \ (72^2 = 5184 \le 3\cdot 2144)', r'\text{(Cauchy--Schwarz) in wide arithmetic}'),
 ('Abstract.two_mul_sumOver_le', r'2aS\le Q+na^2', r'\text{in wide arithmetic}'),
 ('Abstract.excessPotential_drop', r'S\ \text{same},\ Q\ \text{drops by }\ge 2\Rightarrow E\ \text{drops by}\ge 2', r'\text{same for } f=\val{\rg F}'),
], 'B')

section('shift', 'One move: bounded shifts', r"""
A shift moves $d$ units from $u$ to $v$. The guarded shift $T^{c}_{uv}$ moves
$t=\min(f_u\tsub c,\hg(f_u,f_v))$: never below the floor $c$, never past the midpoint.""", ['reg_halfgap', 'columns_transfer'], [
 ('Abstract.sumOver_shift', r'd\le f_u\Rightarrow S(\text{shift}) = S(f)', r'\text{the register sum is unchanged}' + REG),
 ('Abstract.sqSumOver_shift_add Abstract.sqSumOver_shift_lt Abstract.sqSumOver_shift_drop', r'0<d,\ 2d\le f_u-f_v\Rightarrow Q\ \text{drops by}\ \ge 2', r'\text{same for } f=\val{\rg F}'),
 ('Abstract.shift_lower_bound', r'd\le f_u-c\Rightarrow\text{all entries}\ge c', r'\text{no register goes below } \rg c'),
 ('Abstract.shiftAmount_eq_halfGap', r'c\le f_v\Rightarrow t=\hg(f_u,f_v)', r'\text{the min with } \rg x\tsub\rg c \text{ is inactive}'),
 ('Abstract.guardedShift_drop_or_eq', r'Q(T^{c}_{uv}f)+2\le Q(f)\ \lor\ T^{c}_{uv}f=f', r'\text{each register move is productive or a no-op}'),
 ('Abstract.excessPotential_guardedShift_drop', r't>0\Rightarrow E\ \text{drops by}\ge 2', r'\text{same for } f=\val{\rg F}'),
 ('Abstract.perturbedShift_eq_of_le', r'e\le b\Rightarrow\text{the perturbed shift is the guarded shift}', r'\text{shock}\leu\text{buffer: same registers}'),
 ('Abstract.sumOver_perturbedShift Abstract.sumOver_perturbedShift_le', r'S(\text{perturbed}) + \text{loss} = S(f);\ S\ \text{can only fall}', r"\textstyle\sum_i\val{\rg F^{\prime}_i} + \text{loss} = \sum_i\val{\rg F_i}"),
], 'B')

section('sweep', 'Sweeps: one pass over a schedule', r"""
$\Sw{P}$ applies $T^{c}_{uv}$ for each $(u,v)$ of the schedule $P$ in order. A schedule is
supported if all its agents are in $L$.""", ['run_sweep', 'run_balanced'], [
 ('Abstract.sweep_drop_or_eq Abstract.sweep_excess_drop_or_eq', r'Q\ (\text{or } E)\ \text{drops by}\ge 2\ \lor\ \Sw{P}f=f', r"Q(\val{\Swr{P}\rg F})+2\le Q(\val{\rg F})\ \lor\ \Swr{P}\rg F=\rg F"),
 ('Abstract.sweep_eq_self_iff', r'\Sw{P}f=f\iff t_{uv}=0\ \forall (u,v)\in P', r'\text{every scheduled shift amount register is } \rg 0'),
 ('Abstract.sweep_eq_self_iff_balanced', r'c\le f\Rightarrow(\Sw{P}f=f\iff f_u\le f_v+1\ \forall(u,v)\in P);\ \ 26\le 27,\ 20\le 27', r'\texttt{sweepBV\_eq\_self\_iff}'),
 ('Abstract.sweep_stabilises Abstract.sweep_stabilises_half Abstract.sweep_stabilises_excess', r'\exists k\le\lfloor Q/2\rfloor\ (\le\lfloor E/2\rfloor):\ \Sw{P}^{k}f\ \text{fixed};\ \ 1\le 208', r'\texttt{sweepBV\_stabilises}'),
 ('Abstract.sweep_reaches_balanced', r'\exists k\le\lfloor Q/2\rfloor:\ \Sw{P}^{k}f\ \text{balanced on } P', r"\exists k\le\lfloor Q(\val{\rg F})/2\rfloor:\ \val{\rg F^{(k)}_u}\le\val{\rg F^{(k)}_v}+1\ \forall(u,v)\in P,\ \ \rg F^{(k)}=(\Swr{P})^{k}\rg F"),
], 'B')

section('spread', 'Spread along walks', r"""
If $f$ is balanced on every scheduled pair, values can differ by at most one per step along any
walk in the schedule graph.""", [], [
 ('Abstract.Walk.spread', r'\text{walk } i\leadsto k \text{ of length } n\Rightarrow |f_i-f_k|\le n', r'\text{same for } \val{\rg F}'),
 ('Abstract.spread_le_of_walks', r'\text{all walks}\le D\Rightarrow\max f-\min f\le D', r"\max_i\val{\rg F_i}-\min_i\val{\rg F_i}\le D"),
 ('Abstract.walk_down Abstract.walk_up Abstract.path_walks', r'\text{on the path } 0,\dots,n:\ i\leadsto k \text{ in } |i-k|\le n \text{ steps}', r'\text{the same count of steps between any two register addresses}'),
 ('Abstract.stair_balanced Abstract.diameter_law_tight', r'f_i = c+i:\ \text{settled, all walks}\le n,\ f_n - f_0 = n', r'\text{neighbouring registers differ by one unit; the ends differ by } n'),
 ('Abstract.ex_staircase', r'(10,11,12,13,14) \to (10,11,12,13,14):\ \text{spread } 4 = \text{length}', r'\text{kernel-checked by evaluation}'),
 ('Abstract.sweep_reaches_spread_le', r'\exists k:\ \text{spread of }\Sw{P}^{k}f\le D', r"\exists k:\ \max_i\val{\rg F^{(k)}_i}-\min_i\val{\rg F^{(k)}_i}\le D"),
], 'B')

section('relabel', 'Relabelling', r"""
Renaming agents by a bijection $\sigma$ changes nothing that matters.""", [], [
 ('Abstract.sumOver_relabel Abstract.sqSumOver_relabel', r'S,\ Q\ \text{invariant under renaming}', r'\text{register file permutation}'),
 ('Abstract.sweep_relabel', r'\Sw{\sigma P}(f\circ\sigma^{-1}) = (\Sw{P}f)\circ\sigma^{-1}', r'\text{same with registers}'),
], 'B')

section('residues', 'Residues: the C arithmetic in $\\mathbb N$', r"""
Three facts that make the bounded machine formulas exact.""", ['reg_high'], [
 ('Abstract.cap_inactive', r'x<M\Rightarrow\min(t,\ M-1-y) = t', r'\text{with } M=2^{w}\text{: the headroom cap never binds}'),
 ('Abstract.shifted_target_lt', r'x,y,c<M\Rightarrow\max(c,\ y+t\tsub p)<M', r'\text{the recipient register never overflows}'),
 ('Abstract.pair_total_preserved', r'c\le y,\ e\le b\Rightarrow (x-t)+\max(c,\ y+t\tsub(e\tsub b)) = x+y;\ \ 26+26 = 40+12', r'\texttt{pair\_total\_reg}'),
], 'B')

section('digits', 'Fixed-width digit words', r"""
A word of $K$ base-$R$ digits stores $n\bmod R^K$.""", ['codec'], [
 ('Abstract.valueOf_digitsOf', r'\text{value of the } K \text{ digits of } n = n\bmod R^{K}', r'R=2:\ \text{truncation to } K \text{ bits}'),
 ('Abstract.digitsOf_valueOf', r'\text{digits of the value of a word} = \text{the word}', r'\text{bit pattern round-trip}'),
 ('Abstract.mod_mul_of_pos', r'x\bmod ab = x\bmod a + a\,(\lfloor x/a\rfloor\bmod b)', r'a=2^{i}:\ \text{low bits, then next bits}'),
], 'B')

section('schedules', 'Any order: runs and fairness', r"""
A run picks pair $s(t)$ at step $t$ in any order. Productive steps (those that move something) are
bounded by the excess potential.""", ['mean'], [
 ('Abstract.excessPotential_run_add', r'E(\text{run}_t)+2\cdot\#\text{productive}\le E(f)', r"E(\val{\rg F_t})+2\cdot\#\text{productive}\le E(\val{\rg F})"),
 ('Abstract.productiveCount_le', r'\#\text{productive steps}\le\lfloor E(f)/2\rfloor;\ \ 2\le 5', r'\text{counter bound } E\shr 1'),
 ('Abstract.run_const_of_stall Abstract.unproductive_of_stall', r'\text{no productive step in a window}\Rightarrow\text{state constant}', r"\text{every shift-amount register is } \rg 0 \text{ in the window}\Rightarrow\rg F_{a+i}=\rg F_a"),
 ('Abstract.run_stays_of_balanced', r'\text{balanced on all used pairs}\Rightarrow\text{run stays}', r"\val{\rg F_u}\le\val{\rg F_v}+1\ \forall (u,v)\Rightarrow \rg F_{t}=\rg F_T\ \ (t\ge T)"),
 ('Abstract.fair_run_reaches_balanced', r'\text{every pair used in each window of } W\Rightarrow\text{balanced by } W(\lfloor E/2\rfloor+1)', r"\val{\rg F_u}\le\val{\rg F_v}+1 \text{ after } W(\lfloor E/2\rfloor+1) \text{ register steps}"),
 ('Abstract.sqSumOver_guardedShift_add_sq Abstract.sqSumOver_run_add_runSqVolume Abstract.two_runSqVolume_le_excessPotential', r'Q(\text{run}_t)+2\sum d_k^2\le Q(f),\ \ 2\sum d_k^2\le E(f)', r"\text{the squares of the shift-amount registers, doubled, never exceed the starting excess}"),
 ('Abstract.runVolume_weighted Abstract.runVolume_eq_zero_of_productiveCount_eq_zero Abstract.runVolume_sq_le', r'V=\sum d_k,\ m=\#\text{productive}:\ \ V^2\le m\sum d_k^2', r"2ab\,V\le a^2 m+b^2\textstyle\sum d_k^2 \text{ for all weights } a,b"),
 ('Abstract.two_runVolume_sq_le Abstract.ex_runVolume_bound_attained', r'2V^2\le m\cdot E(f);\ \ (10,0):\ 2\cdot 5^2=1\cdot 50', r"2\cdot 101_2^{\,2}=1\cdot 110010_2"),
 ('Abstract.runVolume_succ Abstract.runSqVolume_succ Abstract.productiveCount_succ', r'V_{t+1}=V_t+d_t,\ \ Q_{t+1}=Q_t+d_t^2,\ \ m_{t+1}=m_t+[d_t>0]', r"\text{three counters, each advanced by the shift-amount register of step } t"),
 ('Abstract.eq_of_sq_add_sq_le Abstract.runVolume_weighted_slack', r'x^2+y^2\le 2xy\Rightarrow x=y;\ \ 2abV+(a-b\,d_k)^2\le a^2m+b^2Q', r"\text{the weighted bound keeps one step's own slack: } a^2+(b\,d_k)^2 \text{ against } 2a(b\,d_k)"),
 ('Abstract.stepAmount_eq_of_runVolume_sq_eq Abstract.runVolume_mul_eq_of_uniform Abstract.runVolume_sq_eq_iff', r'V^2=m\,Q\iff m\cdot d_k=V \text{ for every productive step } k', r"\text{tight exactly when every nonzero shift-amount register holds the same value}"),
], 'B')

section('profile', 'Outcome profile', r"""
A schedule is complete if it contains every ordered pair. Then the final state takes only the
values $q=\lfloor S/n\rfloor$ and $q+1$, and the number at $q+1$ is $S\bmod n$.""", ['profile'], [
 ('Abstract.bracket_sumOver_eq Abstract.bracket_sumOver_le', r'(2q+1)S \;(=,\le)\; Q+n\,q(q+1)', r'\text{in wide arithmetic}'),
 ('Abstract.countVal_eq', r'\#\{i:f_i=q+1\} = \textstyle\sum (f_i-q),\ \#\{f_i=q\} = n-\text{that}', r'\text{population count}'),
 ('Abstract.profile_of_close', r'\text{all within }1\Rightarrow f_i\in\{\lfloor S/n\rfloor,\lfloor S/n\rfloor+1\}', r"\val{\rg F_i}\in\{q,q+1\},\ q = \lfloor S/n\rfloor\ \ (\text{one unsigned division})"),
 ('Abstract.sqSumOver_le_of_profile', r'\text{the level profile minimises } Q \text{ for fixed } S', r"Q(\val{\rg F})\le Q(\val{\rg G}) \text{ if } \rg F \text{ is level and the totals agree}"),
 ('Abstract.sweep_reaches_profile', r'\exists k\le\lfloor E/2\rfloor:\ \Sw{P}^{k}f\ \text{has the level profile};\ \ (4,0,0)\to(1,2,1)', r"\exists k\le\lfloor E/2\rfloor:\ \val{\rg F^{(k)}_i}\in\{q,q+1\}\ \forall i"),
], 'B')

section('mean', 'Distance from the mean', r"""
Level states sit within one unit of the mean: $|n f_i - S| < n$.""", [], [
 ('Abstract.length_mul_lt_sumOver_add Abstract.sumOver_lt_length_mul_add', r'n f_i < S+n,\ \ S<n f_i+n', r"n\val{\rg F_i} < S+n,\ \ S< n\val{\rg F_i}+n"),
 ('Abstract.sweep_reaches_mean', r'\exists k\le\lfloor E/2\rfloor:\ |n\,(\Sw{P}^{k}f)_i - S|<n', r"\exists k\le\lfloor E/2\rfloor:\ |n\val{\rg F^{(k)}_i}-S|<n"),
], 'B')

section('averaging', 'Exact averaging', r"""
At doubled resolution the midpoint is exact: $(f_u,f_v)\mapsto(f_u+f_v,\ f_u+f_v)$ and all others
doubled.""", ['averaging'], [
 ('Abstract.parallelogram', r'2(x+y)^2+2|x-y|^2 = (2x)^2+(2y)^2', r'\texttt{parallelogram\_reg} \text{ (mod } 2^{w})'),
 ('Abstract.sumOver_averageStep', r'S(\text{avg}) = 2S(f)', r'\text{one-bit left shift of the total}'),
 ('Abstract.sqSumOver_averageStep', r'Q(\text{avg})+2|f_u-f_v|^2 = 4Q(f)', r'\text{in wide arithmetic}'),
 ('Abstract.averageStep_eq_double_iff', r'\text{avg} = 2f\iff f_u=f_v', r"\text{avg}(\rg F) = \rg F\ll 1 \iff \rg F_u = \rg F_v"),
], 'B')

section('integers', 'Integer states', r"""
Integer states above a floor $m$ run as natural numbers after subtracting $m$ (the lift); on a
machine this is the offset (bias) encoding.""", ['integers'], [
 ('Abstract.intShift_eq Abstract.intSweep_eq Abstract.iter_intSweep_eq', r'F = m + \text{lift}(F):\ \text{integer moves} = m + \mathbb N\text{ moves}', r'\text{store } F-m \text{ unsigned; add } m \text{ back on read}'),
 ('Abstract.intSum_intSweep', r'\text{integer total conserved};\ \ -7+5+0 = -2 = -1-1+0', r"\textstyle\sum_i(m+\val{\rg F_i}) \text{ conserved (offset registers)}"),
 ('Abstract.intSweep_eq_self_iff', r'\text{fixed}\iff F_u\le F_v+1', r"\text{fixed}\iff \val{\rg F_u}\le\val{\rg F_v}+1\ \ (\text{the offset cancels})"),
 ('Abstract.intSweep_stabilises', r'\exists k\le\lfloor E(\text{lift})/2\rfloor\ \text{fixed}', r"\exists k\le\lfloor E(\val{\rg F})/2\rfloor \text{ fixed}"),
], 'B')

section('game', 'The care game', r"""
Payoffs: mutual care gives $B$; defecting against care gives $(B+S)\tsub P$; otherwise $0$.
Iterated payoffs are sums over rounds.""", ['game'], [
 ('care_nash_equilibrium', r'S\le P\Rightarrow (B+S)\tsub P\le B', r'\text{same with unsigned values}'),
 ('defect_defect_nash', r'0\le 0', r"\rg 0\leu \rg 0"),
 ('OrderedTruncMonoid.lt_irrefl', r'\lnot(a<a)', r"\lnot(\rg a <_u \rg a)"),
 ('care_strict_nash strict_nash_iff_care', r'0<B,\ S<P\Rightarrow\text{care is the unique strict equilibrium}', r"\rg 0 <_u \rg B,\ \rg S<_u\rg P\Rightarrow \text{only Care passes the strict test}"),
 ('defect_not_strict_nash', r'\text{defect is never strict}', r"\text{the strict test } \rg 0 <_u \rg 0 \text{ fails}"),
 ('iterated_care_dominates_unilateral_deviation', r'S\le P\Rightarrow\text{deviating never pays over any history}', r"\text{per round } (\val{\rg B}+\val{\rg S})\tsub\val{\rg P}\le\val{\rg B}\text{, summed over any history}"),
 ('grim_deviation_unprofitable grim_deviation_profitable', r'S\le P+rB\iff\text{grim deviation with } r \text{ rounds left does not pay};\ \ 24<30', r"\val{\rg S}\le\val{\rg P}+r\val{\rg B}\iff \text{no gain};\ \ \rg{1\,1000} <_u \rg{1\,1110}"),
], 'B')

section('network', 'The mutual-aid network', r"""
A population is a duplicate-free list of agents; mass is $S$, energy is $Q$. The mutual-aid step
is the guarded shift with floor $f_{\min}$; the schedule step is a sweep.""", ['run_sweep', 'run_sums'], [
 ('Network.mutualAidStep_spec', r'f_v+2\le f_u\Rightarrow \text{move } \min(f_u-f_{\min},\lfloor(f_u-f_v)/2\rfloor)', r'\texttt{halfGapBV}, \texttt{shiftAmountBV}'),
 ('Network.mutualAidShockStep_eq_of_healed Network.mutualAidShockStep_eq_of_resilience', r'\text{shock}\le\gamma\ (\text{or } h\le\eta,\ s\le\xi,\ \xi+\eta\le\gamma)\Rightarrow\text{no loss}', r'\text{same with unsigned compares}'),
 ('Network.scheduleStep_fixed_iff_balanced', r'\text{fixed}\iff f_u\le f_v+1\ \forall (u,v)', r'\texttt{sweepBV\_eq\_self\_iff}'),
 ('Network.iteratedScheduleStep_converges Network.iteratedScheduleStep_converges_half Network.iteratedScheduleStep_converges_excess', r'\text{fixed within } Q,\ \lfloor Q/2\rfloor,\ \lfloor E/2\rfloor \text{ epochs};\ \ 1\le 208', r'\texttt{sweepBV\_stabilises}'),
 ('Network.iteratedScheduleStep_reaches_balanced Network.iteratedScheduleStep_reaches_spread_le', r'\text{balanced, spread}\le D', r"\val{\rg F^{(k)}_u}\le\val{\rg F^{(k)}_v}+1,\ \ \text{spread}\le D\ \text{after } k \text{ register epochs}"),
 ('Network.shockStreamStep_totalMass_le Network.totalMass_le_shockStreamStep_add', r'S\ \text{after shocks}\le S,\ \ S\le S\text{ after}+\text{net shock}', r"\textstyle\sum\val{\rg F^{\prime}}\le\sum\val{\rg F}\le\sum\val{\rg F^{\prime}}+\text{net shock}"),
], 'B')

section('outcomes', 'Outcomes', r"""
Consequences for the network of the profile, mean and any-order results.""", ['profile', 'mean'], [
 ('Outcomes.iteratedScheduleStep_reaches_profile Outcomes.iteratedScheduleStep_reaches_mean', r'\text{complete schedule}\Rightarrow\text{level profile within }\lfloor E/2\rfloor\text{ epochs}', r"\val{\rg F^{(k)}_i}\in\{q,q+1\},\ \ k\le\lfloor E/2\rfloor"),
 ('Outcomes.mutualAid_productive_steps_le', r'\#\text{productive}\le\lfloor E/2\rfloor', r"\#\text{productive register steps}\le E\shr 1"),
 ('Outcomes.mutualAid_fair_reaches_balanced', r'\text{fair runs reach balance}', r"\text{fair register runs reach } \val{\rg F_u}\le\val{\rg F_v}+1"),
], 'B')

section('ffi', 'The machine interface', r"""
\texttt{MachineWord} abstracts \texttt{UInt64}, \texttt{UInt32}, \texttt{USize}. The specifications
are proved equal to the $\mathbb N$ formulas, and (Part~A) to bit-level register programs.""", ['reg_route'], [
 ('FFI.effectiveTransfer_eq_unbounded', r't = \min(x\tsub c,\hg(x,y))', r'\texttt{toNat\_effectiveTransferBV}'),
 ('FFI.routeAidSpec_toNat_eq FFI.routeAidDonorSpec_toNat_eq', r"r^{\prime},\ d^{\prime}\ \text{as above}", r'\texttt{toNat\_routeAidBV}, \texttt{toNat\_routeAidDonorBV}'),
 ('FFI.routeAidSpec_floor', r"c\le r^{\prime}", r"\val{\rg c}\le\val{\mathrm{bmax}(\rg c,\ \cdot)}"),
 ('FFI.routeAid_pair_total', r"d^{\prime}+r^{\prime} = x+y", r'\texttt{pair\_total\_reg}'),
 ('FFI.guardToolCallSpec_eq_simple FFI.guardToolCallSpec_nash', r'\text{guard passes}\Rightarrow\text{defecting does not pay}', r'\texttt{guardBV\_eq}'),
 ('FFI.routeAidSpec_eq_mutualAidStep FFI.routeStep_toNat FFI.routeSweep_toNat FFI.iter_routeSweep_toNat FFI.iter_routeSweep_eq', r'\text{word-level steps} = \mathbb N\text{-level steps}', r'\texttt{toNat\_sweepBV}'),
 ('FFI.routeSweep_sumOver_toNat FFI.routeSweep_eq_self_iff FFI.routeSweep_reaches_balanced', r'\text{conservation, fixed points, balance for word states}', r"\textstyle\sum\val{\rg F_i} \text{ conserved};\ \text{fixed}\iff\val{\rg F_u}\le\val{\rg F_v}+1;\ \text{balanced within } \lfloor Q/2\rfloor"),
], 'B')

section('codec', 'Codec', r"""
Bytes as four base-$4$ digits (two bits each), and packets as lists of such words.""", ['codec'], [
 ('Codec.encodeNat_decodeNat Codec.decodeNat_encodeNat', r'\text{decode}\circ\text{encode} = n\bmod 4^{K}', r'\text{2-bit fields of a word}'),
 ('Codec.byte_quat_roundtrip Codec.quat_byte_roundtrip Codec.packet_roundtrip Codec.quat_packet_roundtrip', r'\text{round trips are exact}', r'\text{byte}\leftrightarrow(2,2,2,2)\text{-bit fields}'),
], 'B')

section('design', 'Design formulas (Part IV)', r"""
Quantitative rules for builders, from \lean{Applications.Design}: an exact energy balance, a
lifetime bound on traffic, the minimal deterring sanction, register sizing and checksum
integrity. The companion primer \emph{Fair Flows} tests each by simulation.""", [], [
 ('Design.transfer_dissipation', r'2t\le x-y\Rightarrow (x-t)^2+(y+t)^2+2t(x-y-t)=x^2+y^2;\ \ 26^2+26^2+392 = 40^2+12^2',
  r'\text{mod } 2^{w}\text{ by } \texttt{sq\_shift\_identity\_reg}'),
 ('Design.two_sq_le_dissipation Design.halving_dissipation', r'2t^2\le 2t(x-y-t);\ \ t=\lfloor g/2\rfloor\Rightarrow 2t(g-t) = 2t^2+2t\,(g\bmod 2)',
  r'g\bmod 2 \text{ is the low bit of } g'),
 ('Design.sqSumOver_guardedShift_add_dissipation Design.sqSumOver_sweep_add_dissipation', r'Q(\text{after}) + D = Q(\text{before})', r'\text{same for } f=\val{\rg F}'),
 ('Design.excess_sweep_add_dissipation Design.excess_iter_add_epochDissipation', r'E_k + D_k = E_0;\ \ 24+392 = 416', r'\text{same for } f=\val{\rg F}'),
 ('Design.two_sweepTraffic_le Design.sweepVolume_le_sweepTraffic Design.two_epochTraffic_le_epochDissipation Design.epochVolume_le_epochTraffic Design.lifetime_traffic_le',
  r'2\sum t\le 2\sum t^2\le E_0\ \ \text{over any number of epochs};\ \ 2\cdot 196\le 416',
  r'\text{total register traffic bounded by } E_0(\val{\rg F})'),
 ('Design.minimal_sanction_deters Design.below_minimal_sanction_pays', r'P^{*} = S\tsub rB\ \text{deters; any } P<P^{*} \text{ does not}', r'\text{one unsigned subtraction}'),
 ('Design.sumOver_lt_two_pow Design.register_total_lt', r'f_i<2^{w},\ n\le 2^{k}\Rightarrow S<2^{w+k}', r'\text{a } (w+k)\text{-bit accumulator holds the exact total}'),
 ('Design.regSum_ne_of_single_change', r'\text{one entry changes}\Rightarrow\text{the total changes mod } 2^{w}', r'\rg F_1\wplus\cdots\wplus\rg F_n \text{ detects every single-register error}'),
 ('Design.ex_running_balance Design.ex_minimal_sanction', r'D = 392,\ \sum t = 14,\ \sum t^2 = 196;\ \ P^{*} = (4,0,0,0)\ \text{for } r=0..3', r'\text{kernel-checked by evaluation}'),
], 'B')

section('relay', 'Covenant Relay (Part V)', r"""
Store-and-forward messaging with a bounded copy budget, from \lean{Applications.Relay}: a holder of
$x$ copies meeting a device with $y$ grants $\min(x\tsub 1,\hg(x,y))$ copies.""", [], [
 ('Relay.encounter_binary_spray Relay.encounter_wait', r'x\ge 2,\ y=0\Rightarrow \text{give }\lfloor x/2\rfloor,\ \text{keep } x-\lfloor x/2\rfloor;\ \ x=1\Rightarrow\text{give } 0;\ \ 8\to(4,4)',
  r'\text{give } \rg x\shr 1\text{; a one-copy register is never decremented}'),
 ('Relay.copies_conserved', r'\textstyle\sum_i f_i = L\ \text{in any order of meetings}', r'\text{copy registers always total } L'),
 ('Relay.holder_stays Relay.holders_keep_copies', r'f_i\ge 1\Rightarrow f_i\ge 1\ \text{after any meetings}', r'\text{a nonzero copy register never reaches } \rg 0'),
 ('Relay.excess_fresh Relay.handoffs_le', r'E_0 = L^2-\lfloor L^2/n\rfloor;\ \ \#\text{hand-overs}\le\lfloor E_0/2\rfloor;\ \ L=8,n=10:\ 29', r'\text{hand-over counter bounded by } E_0\shr 1'),
 ('Relay.seqLt_of_lt Relay.seqLt_asymm', r'a<b,\ b-a<2^{w-1}\Rightarrow a \text{ precedes } b;\ \text{never both ways}', r'\rg a\ne\rg b\ \land\ \val{\rg b\wminus\rg a}<2^{w-1}\ \ (\text{serial-number arithmetic})'),
 ('Relay.ex_seq_wrap Relay.ex_spray', r'65535 \text{ precedes } 2 \text{ (16 bits)};\ \ 8\to(2,2,2,2)', r'\text{kernel-checked by evaluation}'),
], 'B')

section('system', 'Rules for the kernel, messenger and witness (Part VI)', r"""
The software in \texttt{system/} is ordinary code. These theorems, from \lean{Applications.System},
are the rules its tests assert on every run.""", [], [
 ('System.rebalance_conserves', r'\textstyle\sum_i \text{credits}_i \text{ unchanged by rebalancing}', r'\text{the kernel asserts the credit total every epoch}'),
 ('System.rebalance_floor', r'\text{credits}_i\ge c \Rightarrow \text{still}\ge c \text{ after rebalancing}', r'\text{no account register is pushed below the floor}'),
 ('System.rebalance_fair', r'\text{complete schedule}\Rightarrow \text{every account}\ge\lfloor S/n\rfloor \text{ within }\lfloor E/2\rfloor\text{ passes};\ \ (9,0,0)\to(3,3,3)', r'\text{no task starves: each gets } S \div n \text{ credits per epoch}'),
 ('System.grant_keeps_one System.grant_le_half_gap', r't\le x-1,\ \ 2t\le x-y', r'\text{the two unsigned comparisons the witness checks on every grant}'),
 ('System.ex_rebalance', r'(9,0,0)\to(3,3,3)\ \text{in two passes}', r'\text{kernel-checked by evaluation}'),
], 'B')

section('parallel', 'Parallel moves (Part VII)', r"""
Moves on disjoint pairs commute, from \lean{Applications.Parallel}: transfers touching four
different holders may happen simultaneously or be observed in either order.""", [], [
 ('Parallel.shiftAmount_congr', r't \text{ depends only on } f_u \text{ and } f_v', r'\text{the amount reads two registers only}'),
 ('Parallel.guardedShift_comm Parallel.sweep_swap', r'\{u,v\}\cap\{a,b\}=\emptyset \Rightarrow T_{ab}T_{uv}f = T_{uv}T_{ab}f;\ \ (40,12,20,2)\to(26,26,11,11)\text{ either way}', r'\text{disjoint register pairs may be updated in parallel}'),
 ('Parallel.ex_parallel', r'\text{both orders give } (26,26,11,11)', r'\text{kernel-checked by evaluation}'),
], 'B')

section('commons', 'Commons: lossy transfers and protected accounts (Part VIII)', r"""
From \lean{Applications.Commons}: what survives when a line loses part of what is sent, and why an
account that never gives can never shrink. The toolkit in \texttt{commons/} is tested against these.""", [], [
 ('Commons.lossy_ledger Commons.lossy_total_le', r'S(\text{after}) + \text{lost} = S(\text{before});\ \ 26+24+2 = 40+12', r'\text{a loss register makes the checksum exact again}'),
 ('Commons.lossy_floor', r'f\ge c \Rightarrow \text{still}\ge c \text{ after a lossy move}', r'\text{no register goes below the reserve}'),
 ('Commons.lossy_pair_descent', r'0<t,\ 2t\le x-y,\ d\le t \Rightarrow (x-t)^2+(y+d)^2 < x^2+y^2', r'\text{in wide arithmetic}'),
 ('Commons.guardedShift_ge_of_ne Commons.protected_never_decreases', r'\text{never a giver}\Rightarrow\text{never decreases}', r'\text{a register no move subtracts from only grows}'),
 ('Commons.ex_lossy', r'14 \text{ sent, } 12 \text{ delivered: } (40,12)\to(26,24),\ 2 \text{ lost}', r'\text{kernel-checked by evaluation}'),
], 'B')

section('reserve', 'Reserve: who pays for the floor (Part IX)', r"""
From \lean{Applications.Reserve}. Every floor theorem above assumes everyone starts at or above
$c$. These say what it costs when someone does not: sharing alone cannot supply a floor, the
shortfall $\sum (c \tsub f_i)$ is the exact price, and nothing cheaper works.""", [], [
 ('Reserve.floor_requires_total Reserve.short_total_leaves_someone_below Reserve.exists_lt_of_sumOver_lt', r'S < n\,c \Rightarrow \exists i,\ f_i < c;\ \ 40+3+12 = 55 \ge 30', r'\text{no rearrangement of registers creates the missing amount}'),
 ('Reserve.topUp_floor Reserve.topUp_ge Reserve.topUp_of_le', r'f_i + (c \tsub f_i) \ge c,\ \ge f_i;\ \ (40,3,12)\to(40,10,12)', r'\text{each register receives only what it lacks}'),
 ('Reserve.topUp_ledger Reserve.funded_conserves Reserve.shortfall_eq_zero', r'S(\text{after}) = S(\text{before}) + \text{shortfall};\ \ 62 = 55 + 7', r'\text{the reserve register is debited by exactly the shortfall}'),
 ('Reserve.shortfall_least Reserve.short_reserve_leaves_someone_below', r'g \ge f,\ g \ge c \Rightarrow S(g) \ge S(f) + \text{shortfall}', r'\text{a reserve below the shortfall leaves a register below } c'),
 ('Reserve.topUp_then_sweep_floor', r'\text{after the top-up, every sweep keeps } f \ge c', r'\text{the precondition of every floor theorem now holds}'),
 ('Reserve.sumOver_mul_right Reserve.sumOver_div_le Reserve.sumOver_le_mul_div_add', r'\sum \lfloor g_i/E \rfloor \le \lfloor \textstyle\sum g_i / E \rfloor;\ \ \sum g_i \le E(\sum \lfloor g_i/E \rfloor + n)', r'\text{integer division loses less than one unit per register}'),
 ('Reserve.levy_le_excess Reserve.levy_total_le Reserve.levy_total_ge Reserve.levy_total_of_short', r'\ell_i = \lfloor (f_i \tsub c)\, m / E \rfloor \le f_i \tsub c;\ \ m - n \le \textstyle\sum \ell_i \le m = \min(D, E)', r'\text{one multiply and one divide per register; no payer goes below } c'),
 ('Reserve.fund_floor Reserve.fund_ledger', r'S(\text{after}) = S(\text{before}) + \text{backstop draw};\ \ 56 = 55 + 1', r'\text{the backstop register is debited by exactly the draw}'),
 ('Reserve.backstopDraw_le Reserve.backstopDraw_of_short', r'\text{draw} \le (D \tsub E) + n;\ \ E \le D \Rightarrow \text{draw} = D - E', r'\text{the group gap plus at most one unit of rounding per register}'),
 ('Reserve.backstop_lasts Reserve.backstop_runs_out', r'k\,d \le R \Rightarrow \textstyle\sum \text{draws} \le R;\ \ R < k\,d \Rightarrow R < \sum \text{draws}', r'\text{sizing the backstop register for } k \text{ rounds}'),
 ('Reserve.fund_of_floor Reserve.backstopDraw_fund', r'f \ge c \Rightarrow \text{fund}(f) = f;\ \ \text{draw}(\text{fund}(f)) = 0', r'\text{a second pass with no new input changes no register}'),
 ('Reserve.backstop_covers_rounds Reserve.backstop_covers_rounds_of_not_short', r'D_t \tsub E_t \le g \Rightarrow \textstyle\sum_t \text{draw}_t \le k\,(g + n)', r'\text{backstop register sized for } k \text{ rounds of } n \text{ accounts}'),
 ('Reserve.total_add_shortfall Reserve.self_sufficient_iff', r'S + D = n\,c + E;\ \ D \le E \iff n\,c \le S;\ \ 55 + 7 = 30 + 32', r'\text{one comparison of the checksum with } n\,c \text{ decides it}'),
 ('Reserve.backstopDraw_le_length_of_total Reserve.backstopDraw_of_short_total', r'n\,c \le S \Rightarrow \text{draw} \le n;\ \ S \le n\,c \Rightarrow \text{draw} = n\,c - S', r'\text{the backstop register supplies exactly the missing checksum}'),
 ('Reserve.fund_then_sweep_floor Reserve.fund_then_sweep_total', r'S(\text{funded, then shared}) = S(\text{before}) + \text{draw};\ \ f \ge c \text{ throughout}', r'\text{funding followed by any sweep: one debit, no register below } c'),
 ('Reserve.spread_ge Reserve.spread_self Reserve.spread_floor Reserve.spread_le', r'g_k = \max(f_k, f_i):\ \ g_k \ge f_k,\ g_i = f_i;\ \ f_i \ge c \Rightarrow g_k \ge c', r'\text{a copy overwrites the smaller register; the source register is unchanged}'),
 ('Reserve.spread_floor_iff Reserve.spread_total_ge', r'\text{reachable} \iff \exists i,\ f_i \ge c;\ \ S(g) \ge S(f)', r'\text{copying needs no debit: the checksum only grows}'),
 ('Reserve.ex_spread', r'(40,3,12) \to (40,40,40):\ 55 \to 120,\ \text{nothing paid}', r'\text{kernel-checked by evaluation}'),
 ('Reserve.shortfall_mono Reserve.shortfall_zero Reserve.kept_of_le Reserve.kept_floor_le', r'c \le c^\prime \Rightarrow D(c) \le D(c^\prime);\ \ D(0) = 0;\ \ D(c) \le r \Rightarrow c \le f_i + r', r'\text{the price of a floor is a non-decreasing counter of the floor}'),
 ('Reserve.largestFloor_le Reserve.largestFloor_kept Reserve.largestFloor_greatest', r'c^\ast = \max\{c \le B : D(c) \le r\}:\ \ c^\ast \le B,\ D(c^\ast) \le r', r'\text{a countdown from the bound stops at the first floor the reserve covers}'),
 ('Reserve.largest_kept_floor Reserve.next_floor_breaks', r'D(c^\ast) \le r < D(c^\ast + 1);\ \ D(c) \le r \Rightarrow c \le c^\ast', r'\text{one more unit of floor overflows the reserve register}'),
 ('Reserve.ex_largest_floor', r'(40,3,12),\ r=5:\ c^\ast = 8,\ D(8)=5,\ D(9)=6', r'\text{kernel-checked by evaluation}'),
 ('Reserve.ex_levy', r'(40,3,12),\ c=10:\ \text{levy } (6,0,0),\ \text{backstop } 1,\ \to (34,10,12)', r'\text{kernel-checked by evaluation}'),
 ('Reserve.ex_reserve', r'\text{floor } 10,\ (40,3,12):\ \text{shortfall } 7,\ \text{reserve } 20 \to 13', r'\text{kernel-checked by evaluation}'),
], 'B')

section('sandpile', 'Sandpile: toppling on a grid always stops (Part X)', r"""
From \lean{Applications.Sandpile}. A cell of an $N\times N$ grid holding four or more grains
topples: it loses four and each neighbour inside the grid gains one. A potential $h$ pays for
every topple, so every run stops; the order of topples does not matter; and no cell overflows
a 62-bit counter. The file uses nothing from the other parts.""", [], [
 ('Sandpile.f1D_eq Sandpile.f1D_bound Sandpile.invariant1_potential_bound', r'f(x) = x\,(N+1-x);\ \ 4 f(x) \le (N+1)^2;\ \ h = f(r)+f(c) \le \lfloor (N+1)^2/2 \rfloor', r'\text{the potential of a cell fits in } 2\lceil\log_2 (N+1)\rceil \text{ bits}'),
 ('Sandpile.discrete_second_diff_1d Sandpile.h_neighbor_r Sandpile.invariant2_laplacian_exact', r'2 f(x) = f(x-1)+f(x+1)+2;\ \ 4h - \textstyle\sum_{\text{4 neighbours}} h = 4 + \text{boundary term}', r'\text{one multiply and four subtractions per cell, exact in } \mathbb{Z}'),
 ('Sandpile.topple_mono Sandpile.topple_add_left', r'z \le z^\prime \Rightarrow T z \le T z^\prime;\ \ z_{rc} \ge 4 \Rightarrow T(z+w) = T z + w', r'\text{adding grains to other registers does not change what a topple does}'),
 ('Sandpile.invariant3_abelian_commutativity Sandpile.topple_comm', r'z_{r_1c_1} \ge 4,\ z_{r_2c_2} \ge 4 \Rightarrow T_1 T_2 z = T_2 T_1 z', r'\text{two legal updates give the same registers in either order}'),
 ('Sandpile.stepStar_preserves_valid Sandpile.cert01_lyapunov_descent', r'\Psi(\text{after}) + 4S + \text{loss} \le \Psi(\text{before});\ \ S \le \lfloor \Psi(\text{before})/4 \rfloor', r'\text{a loop counter bounded by } \Psi/4 \text{ suffices for any run of } S \text{ topples}'),
 ('Sandpile.toppleAll_add_burnSeed Sandpile.validBurnScript_to_stepStar Sandpile.validBurnScript_mono Sandpile.cert03_dhar_burning_soundness', r'\text{seed the edge, topple each of the } N^2 \text{ cells once, return to } z', r'\text{a script of } N^2 \text{ legal updates, checked step by step}'),
 ('Sandpile.topple_other_ge Sandpile.run_untouched_ge Sandpile.settles_topples Sandpile.count_dropFirst Sandpile.pull_first Sandpile.least_action', r'\text{legal run } s,\ \text{legal settling run } t \Rightarrow \#_v(s) \le \#_v(t) \text{ for every cell } v', r'\text{no legal schedule of updates fires a register more often than one that finishes}'),
 ('Sandpile.legal_of_stable Sandpile.stepStar_to_run Sandpile.stabilization_unique Sandpile.settles_to_stabilize', r'\text{two legal settling runs: } \#_v(s) = \#_v(t) \text{ for every } v, \text{ and both end at stabilize}(z)', r'\text{any legal schedule that finishes leaves the same registers}'),
 ('Sandpile.cert02_dynamic_overflow_immunity', r'N \le 2^{29},\ \text{at most } 4N^2+1 \text{ grains} \Rightarrow \text{every cell} < 2^{62}-1', r'\text{no 64-bit signed counter overflows during any run}'),
 ('Sandpile.runVerifiedBurnScript_sound Sandpile.findDharBurningScript_sound Sandpile.stabilize_sound', r'\text{stabilize}(z) \text{ is stable, reached in } S \le \lfloor \Psi(z)/4 \rfloor \text{ topples}', r'\text{the executable checker accepts only scripts of legal updates}'),
], 'B')
