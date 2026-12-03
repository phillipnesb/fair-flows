# Cosmic Covenant Protocol (RFC-0001) — machine-checked

A zero-dependency Lean 4 formalization (core library only, no Mathlib) of cooperative
resource redistribution: conservation, lower bounds, a quadratic potential, convergence,
equilibria, shock absorption, fixed-width execution and a positional codec — together with a
reference C implementation proved equal to its Lean specification.

Checked with **Lean 4.14.0** and **Lean 4.36.0**. Every declaration depends at most on the
standard axioms `propext` and `Quot.sound` (no `Classical.choice`, no `sorry`, no native
evaluation); the build fails otherwise.

## Layout

Part I proves everything in neutral mathematical terms; Part II restates it in the RFC-0001
vocabulary as short corollaries; Part III translates it back into the two concrete
arithmetics — base-10 numerals computed by hand and base-2 words computed by a `w`-bit machine;
Part IV extracts design formulas for builders, tested by the simulations in `sim/`.

| Module | Contents |
|---|---|
| **Part I — abstract core** | |
| `Algebra` | ordered monoids, `foldSum`, permutation invariance, choice-free `if_pos'`/`if_neg'` |
| `Abstract.Quadratic` | shift identity for `x² + y²`, `2ay ≤ a² + y²`, bracket `(2q+1)x ≤ x² + q(q+1)` |
| `Abstract.Iteration` | `iter`, stabilisation under an ℕ-valued potential, minimum-drop bounds, stall lemma |
| `Abstract.Sums` | `sumOver`, **local update lemmas**, Cauchy–Schwarz in ℕ, excess potential |
| `Abstract.Shift` | `shift`, bounded `guardedShift`, clipped `perturbedShift` and its exact accounting |
| `Abstract.Sweep` | sweeps: conservation, bounds, convergence (`Σf²/2`, excess/2), fixed points = balanced |
| `Abstract.Schedules` | arbitrary (adversarial) step orders: bounded work; fair schedules reach balance; volume against moves `2V² ≤ m·E(f)` in any order (`two_runVolume_sq_le`); `V² = m·Σd²` exactly when every productive step moved the same amount (`runVolume_sq_eq_iff`) |
| `Abstract.Profile` | complete schedules: values `⌊S/n⌋`/`⌈S/n⌉`, counts, minimal `Σf²` |
| `Abstract.Mean` | distance from the exact mean: `\|n·f i − S\| < n` (complete), `≤ n·D` (diameter `D`) |
| `Abstract.Spread` | two-way walks bound the spread at equilibrium; the bound is attained on every path by a staircase (`diameter_law_tight`) |
| `Abstract.Relabel` | sweeps commute with bijective relabelling |
| `Abstract.Averaging` | exact pairwise averaging (rational dynamics in integer coordinates) |
| `Abstract.Integers` | ℤ-valued states reduce to the ℕ dynamics by translation |
| `Abstract.Residues` | bounded arithmetic agrees with ℕ below the modulus |
| `Abstract.Digits` | radix-`R` digit sequences ↔ `[0, Rᴷ)` |
| **Part II — protocol vocabulary** | |
| `Protocol.Game` | stage game, Nash/Pareto, unique strict equilibrium, grim-trigger repeated game |
| `Protocol.Network` | populations, mutual aid, schedules, shock streams, sanctuary resilience |
| `Protocol.Outcomes` | any-order bound, fair streams, outcome profile, exact mean |
| `Protocol.FFI` | `MachineWord` residues, overflow-safe updates, whole-state refinement, C entry points |
| `Protocol.Codec` | quaternary byte and `ByteArray` codecs |
| `Compat` | former names as deprecated aliases |
| **Part III — human and machine arithmetic** | |
| `Representations.Numerals` | positional numerals in any base `b ≥ 2`; decimal and binary; last `K` digits = `n mod bᴷ` |
| `Representations.Columns` | column addition and subtraction with carries/borrows (any base), borrow flag = comparison, wrap-around = ten's/two's complement, short division, halving = right shift in binary, `halfGap` and the transfer by hand, the full adder |
| `Representations.Machine` | `w`-bit registers (`BitVec w`): every protocol operation written as `ccp.c` does equals its ℕ formula for **every** width (no overflow), bridges to `UInt64`/`UInt32`/`USize` and the C entry points, register sweeps, identities that survive overflow, a conserved wrap-around checksum |
| `Representations.Examples` | 27 worked base-10/base-2 examples, generated from `report/spec.py` |
| **Part IV — design formulas** | |
| `Applications.Design` | exact dissipation law `Q(after) + 2t(x−y−t) = Q(before)` and lifetime balance `E_k + D_k = E₀`; lifetime traffic bound `2Σt ≤ 2Σt² ≤ E₀` with parity correction; minimal deterring sanction `P* = S ∸ rB` (tight); register sizing `S < 2^(w+k)`; single-change detection by the wrap-around checksum |
| **Part V — Covenant Relay** | |
| `Applications.Relay` | store-and-forward messaging with a bounded copy budget (binary spray-and-wait as the guarded move with floor 1): copies conserved, holders keep a copy, hand-overs bounded in any order; wrap-around sequence numbers compare correctly. Simulated in `sim/relay_sim.py`; described in `docs/Covenant-Relay.pdf` |
| **Part VI — system rules** | |
| `Applications.System` | the rules `system/` is tested against: credits conserved, floor kept, no starvation (`rebalance_fair`); grants keep one copy and never pass the midpoint |
| **Part VII — parallel moves** | |
| `Applications.Parallel` | guarded moves on disjoint pairs commute (`guardedShift_comm`, `sweep_swap`): simultaneous transfers between separate pairs are covered |
| **Part VIII — commons** | |
| `Applications.Commons` | lossy transfers (`lossy_ledger`: after + lost = before; floor kept; pair energy still falls) and protected accounts (`protected_never_decreases`); toolkit in `commons/` |
| **Part IX — reserve** | |
| `Applications.Reserve` | who pays for the floor: sharing alone cannot create one (`short_total_leaves_someone_below`); the shortfall is the exact price (`topUp_ledger`) and nothing cheaper works (`shortfall_least`); after the top-up every floor theorem applies (`topUp_then_sweep_floor`). Filling it: a levy in proportion to what each holds above the floor, which pushes no payer below it (`levy_le_excess`), with an outside backstop that pays the group's gap plus at most one unit of rounding per account (`backstopDraw_le`); how long a backstop lasts (`backstop_lasts`, `backstop_runs_out`). For a good that can be copied, such as a message or a proof, the floor needs no payer: it is reachable exactly when one holder already has it (`spread_floor_iff`) The largest promise a reserve can keep: raising the floor never lowers its price (`shortfall_mono`), so every reserve has a greatest floor it pays in full, and one unit more fails (`largest_kept_floor`, `next_floor_breaks`). |
| **Part X — sandpile** | |
| `Applications.Sandpile` | the Bak-Tang-Wiesenfeld sandpile on an `N × N` grid, self-contained: a potential whose weighted sum drops by at least 4 with every legal topple, so a run of `S` topples has `S ≤ psiH / 4` (`cert01_lyapunov_descent`); legal topples at two sites commute (`topple_comm`), and for whole runs the pile settles one way: two legal runs that settle it topple every cell equally often and end at `stabilize N z` (`least_action`, `stabilization_unique`, `settles_to_stabilize`); a stabiliser proved to end in a stable configuration (`stabilize_sound`); a burning test whose passing configurations return to themselves (`cert03_dhar_burning_soundness`, with `IsRecurrent` as defined in the file); no cell reaches `2^62 - 1` on grids up to `2^29` (`cert02_dynamic_overflow_immunity`). |
| `Tests.KernelTests` / `Tests.Audit` | closed instances by `decide`, `#guard_msgs` checks, axiom audit |
| `Tests.ReportNumerals` / `Tests.ReportNames` | every numeral printed in the report denotes its value; every cited theorem exists |

`c/ccp.c` is the reference C implementation of the three entry points; `c/cbmc_harness.c`
proves it equal to the Lean specifications; `DiffTest.lean` tests it against them.

## System software (`system/`)

Pure-Python, deterministic, integer-only software built on the proved rules; see `docs/HANDBOOK.md`.
`covenant_kernel.py` is a task kernel with capabilities, conserved credits rebalanced by the guarded
move, and a hash-chained log. `covenant_messenger.py` adds end-to-end encryption (standard primitives
from the `cryptography` package), signed copy grants and the Kind Delivery rules.
`covenant_witness.py` classifies observed relay claims as verified, unverifiable or contradicted,
identically for every observer. `python3 system/tests.py` runs 13,053 checks. The code is tested
against the theorems, not itself proved, and has had no security review.

## Licence, pledge and phone page

`LICENSE`: CC0-1.0, a public-domain dedication: free for any use, and no one claims ownership. `PLEDGE.md`: a voluntary promise made and witnessed
with the signed-claims tool; not a licence condition. `phone/covenant-pocket-witness.html`: a
self-contained page that tests the rules on a phone (98,066 cases) and draws them.

## Companion report

`report/build/main.pdf` (57 pages) gives each of the 234 documented theorems its base-10 and
base-2 formula, works 27 examples and catalogues all 437 theorems with their formal statements.
It is generated with the Lean checks from one source: `report/spec.py` (examples, computed by the
reference implementation `report/mirror.py`) and `report/entries.py` (translations).
`scripts/report.sh` regenerates everything, fails if the committed Lean files are stale, if a cited
name does not exist or if a documented theorem has no translation, and typesets the PDF with
XeLaTeX when available.

## Simulations and the primer

`sim/simulate.py` (exact integers, fixed seed, about 6 s) runs 380 randomized and adversarial
executions on complete, star, grid, ring and random networks and asserts every proved formula on
every run; it exits non-zero on any violation. Results are in `sim/results.json`. The primer
*Fair Flows* presents the ten design formulas, the simulations and speculative applications.

## Companion guide

`guide/build/main.pdf` (18 pages) explains the primer portion by portion for a college reader:
significance, historical and scientific context, proof sketches, pitfalls and exercises with answers.
`scripts/guide.sh` regenerates its figures from exact simulations, re-checks every number, exercise
answer and Lean name it quotes (`guide/checks.py`), and typesets it.

## Verify

**One command, any OS:** `python3 verify.py` (see `START_HERE.md`). It needs only Python 3.8+,
uses Lean, a C compiler, XeLaTeX and CBMC when present, reports every step as PASS/SKIP/FAIL and
writes `verify-report.json`. `docker build -t cosmic-covenant . && docker run --rm cosmic-covenant`
runs the full tier in a pinned environment. The commands below are the individual steps.


```sh
lake build CosmicCovenant Tests      # library + kernel tests + axiom audit
lake build difftest && .lake/build/bin/difftest
scripts/report.sh                    # report sources in sync, coverage, names, PDF
python3 sim/simulate.py              # simulations; fails if a proved formula is violated
scripts/verify.sh                    # all of the above + single-file check
LEAN4CHECKER=… CBMC=… scripts/verify.sh   # also kernel replay and CBMC proofs
python3 scripts/amalgamate.py > CosmicCovenant_all.lean   # one standalone file
```

## Main results (Part I name → Part II name)

Statements about equilibria, fairness, the outcome profile and the exact mean assume every
account starts at or above the floor `c` (`∀ i, c ≤ f i`).

* **Conservation, floor, descent** — `sumOver_guardedShift`, `guardedShift_lower_bound`,
  `guardedShift_drop_or_eq` → `mutualAidStep_totalMass`, `_floor`, `_systemEnergy_le`.
* **Equilibria** — `sweep_eq_self_iff_balanced`: fixed points are exactly the states with
  `f u ≤ f v + 1` on every scheduled pair → `scheduleStep_fixed_iff_balanced`.
  With no assumption on the state (`sweep_eq_self_iff_stuck_or_close`): fixed points are
  exactly the states where every scheduled pair has `f u ≤ c` or `f u ≤ f v + 1`.
* **Convergence** — within `Σf²/2` and within `(Σf² − (Σf)²/n)/2` sweeps
  (`sweep_stabilises_half`, `sweep_stabilises_excess`).
* **Any order** — `productiveCount_le`: however steps are chosen, at most `excess/2` of them
  move anything. **Fairness** — `fair_run_reaches_balanced`, `run_stays_of_balanced`.
* **Outcome profile** — `sweep_reaches_profile`, `countVal_eq`, `sqSumOver_le_of_profile`:
  complete schedules end at `⌊S/n⌋`/`⌈S/n⌉` with exactly `S mod n` rounded up, at minimal
  `Σf²`, independent of schedule order and labelling. **Exact mean** — `sweep_reaches_mean`.
* **Shocks** — exact accounting `sumOver_perturbedShift`; streams lose at most their net shock;
  `mutualAidShockStep_eq_of_resilience` connects `sanctuary_shock_healing` to the dynamics.
* **Game** — `strict_nash_iff_care`: mutual Care is the unique strict symmetric equilibrium
  (mutual Defect is only weak); `grim_deviation_unprofitable` / `_profitable`: defecting with
  `r` rounds left pays exactly when `S > P + r·B`.
* **Fixed width** — `iter_routeSweep_eq`: residue execution of any width equals the unbounded
  dynamics, as register states; `routeAid_pair_total`, `routeAidSpec_floor`.
* **Beyond ℕ** — `intSweep_eq` (ℤ by translation), `sqSumOver_averageStep` (exact averaging
  lowers the potential by exactly half the squared gap).
* **By hand and by circuit** — `ofDigits_transfer`: the transfer `min (x ∸ c) (halfGap x y)`
  computed with column subtraction, the borrow test and short division is correct in every
  base; `subColumns_borrow_iff` (the borrow flag is the comparison), `subColumns_wrap`
  (ten's/two's complement), `shortDiv_binary` (halving is a right shift), `column_eq_fullAdder`.
* **Registers** — `toNat_sweepBV`: a sweep written with `w`-bit register operations equals the
  ℕ sweep for every width and every state, so registers never overflow; `regSum_sweepBV`
  (wrap-around checksum conserved); `sq_shift_identity_reg`, `parallelogram_reg` (identities
  hold modulo `2^w` even when squares overflow); `ccpRouteAid_toBitVec` (the C entry point is
  the bit-level program).

## Dictionary

| Protocol term | Abstract concept |
|---|---|
| observer / frame independence | invariance under list permutation and relabelling |
| population, agents | duplicate-free list `L : List ι` |
| flourishing state, total mass | `f : ι → ℕ`, `sumOver L f` |
| system energy (Lyapunov) | `sqSumOver L f = Σ (f i)²` |
| transfer / mutual aid | `shift` / `guardedShift` |
| dignity floor | uniform lower bound `c ≤ f i` |
| shock, sanctuary buffer | perturbation `e`, buffer `b`, clipped at the bound |
| routing schedule, epoch | `sweep` over index pairs, `iter` |
| equilibrium / network diameter | `f u ≤ f v + 1` on pairs / length of two-way walks |
| machine word | residues `< 2 ^ w` |
| reserve, levy, backstop | `topUp` pays each account `c ∸ f i`; `levy` takes `⌊(f i ∸ c)·m / E⌋`; `backstopDraw` is the remainder |
| Care / Defect | `s ≤ p → (b + s) − p ≤ b` in a truncated ordered monoid |

## Conventions

* Part II names follow `<operation>_<property>`, one fact per lemma
  (`mutualAidStep_floor`, `scheduleStep_totalMass`, …).
* Lemmas are written to be stable across Lean versions (e.g. `List.mem_cons.mpr` instead of
  `List.mem_cons_self`, own `if_pos'`), so the same source builds on 4.14.0 and 4.36.0.

## Limits

* Final states depend on schedule order (a kernel test exhibits two orders); what is
  order-independent is proved: totals, convergence bounds, equilibrium conditions and, on
  complete schedules, the outcome profile.
* Below the floor those statements do not apply: with floor 5 and two accounts holding 3 and 0,
  no move is allowed, so the state is fixed without being balanced and never reaches the
  outcome profile (a kernel test exhibits it; `sweep_eq_self_iff_stuck_or_close` says exactly
  which states are fixed). Part IX is about getting above the floor.
* Asymptotic convergence of exact (rational) averaging needs limits and is not formalized;
  core Lean has no ℚ or ℝ.
* The C proofs cover `c/ccp.c`; another C implementation should be re-checked with
  `scripts/cbmc.sh` and `difftest`. CBMC checks the 64-bit build (`size_t` = 64 bits).
* Part III's register theorems cover the arithmetic of `ccp.c` at every width; the C source
  itself is tied to Lean by `difftest` and CBMC, not by a Lean proof about C.
* Part IX says what a floor costs and proves the levy-then-backstop rule that pays it. It does
  not model where the backstop comes from, and it treats funding as separate rounds between
  sharing sweeps, not interleaved with single moves.
* Part X defines `IsRecurrent` by the burning test's own return to the starting configuration.
  It is not proved equal to the usual definition of a recurrent state of the sandpile Markov
  chain. It is tested equal on 1 × 1, 2 × 2 and 3 × 3 grids: `sandpile/tests.py` finds that the
  burning test accepts exactly the states reachable from the full grid by adding grains and
  stabilising (4, 192 and 100,352 of them, the determinant of the grid Laplacian each time).
  Part X uses nothing from Parts I to IX and is not connected to them by a theorem.
* States are functions, so evaluating long runs is exponential in nesting depth; this
  affects `decide`/`#eval` on concrete instances, not the proofs.
