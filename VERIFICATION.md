# Verification record

Release 1.4.0 (30 November 2026) — 26 library modules (Part IV adds `Applications.Design`),
429 written theorems (22 of them deprecated aliases), 56 kernel-evaluated examples plus the
Part IV running-example checks, and 72 numeral checks. Generated single file:
`CosmicCovenant_all.lean` (sha256 `43947f4654a84a2fedc5b9d9c08f5227e5a0b9a121f5735ca697d12cfa53a20c`).
C implementation: `c/ccp.c` (sha256 `15585f5f98d0ad1bac1fa9a969a4572df4e65f38e262fc66adb2b9bc07079714`,
unchanged since 1.2.0).

| Check | Lean 4.14.0 | Lean 4.36.0 |
|---|---|---|
| Clean `lake build` (library, kernel tests, report tests, audit) | pass, 0 warnings (29 s) | pass, 0 warnings (14 s) |
| Axiom audit (`Tests.Audit`, fails the build otherwise; minimum 440 theorems) | 503 theorems: only `propext`, `Quot.sound` | 474 theorems: only `propext`, `Quot.sound` |
| Kernel tests (`decide`) and `#guard_msgs` runtime checks | pass | pass |
| Report examples (`Representations.Examples`, 27 × `decide`) | pass | pass |
| Report numerals (`Tests.ReportNumerals`, 72 × `decide`) and names (`Tests.ReportNames`, 269 `#check`s) | pass | pass |
| Single-file amalgamation, plain `lean` | pass (24 s) | pass (10 s) |
| C differential test (`difftest`, 10,435,072 cases) | 0 mismatches | — |
| `lean4checker` v4.14.0, every module of `CosmicCovenant` and `Tests` replayed | pass (16 s) | — |
| `lean4checker --fresh CosmicCovenant.Applications.Design` (from an empty environment) | pass (36 s) | — |

The audit counts differ between versions because the compiler generates different
auxiliary declarations; the written theorems are the same.

## Release 1.5.0 addendum: Covenant Relay

`Applications.Relay` builds on Lean 4.14.0 (audit: 516 theorems) and 4.36.0 (487 theorems), 0 warnings,
only `propext` and `Quot.sound`. `sim/relay_sim.py` (2,400 messages, fixed seed) asserts the proved
invariants on every message: 0 violations; at most 10 hand-overs against a proved bound of 29-32.
Its delivery, delay and airtime figures are a model with stated assumptions, not a field test.
Figures elsewhere in this record are from release 1.4.0 unless re-run by `verify.py`.

## Release 1.6.0 addendum: kernel, messenger, witness

`Applications.System` and `Applications.Parallel` (disjoint moves commute) build on Lean 4.14.0
(audit: 526 theorems) and 4.36.0 (497), 0 warnings.
`system/tests.py`: 13,053 checks pass (10,029 kernel checks need only Python; the rest need the
`cryptography` package and are reported as skipped without it). They assert the proved rules on
randomised runs, determinism of the kernel (equal log hashes), capability denial, encryption
round-trips and tamper rejection, every Kind Delivery rule, order-independence of the witness
report, and detection of six attacks, each of which stays contradicted under added or removed
honest frames. While writing the tests, an honest run was wrongly flagged: the witness had bounded
a device's cumulative received copies by the budget, but copies can flow back; the rule now bounds
the current holding. The system code is tested, not proved, and has had no security review.
Full strict verification of this release (Linux x86-64, Lean 4.14.0, gcc, XeLaTeX, CBMC 6.11.0,
lean4checker): 15 passed, 0 skipped, 0 failed.

## Release 1.7.0 addendum: commons

`Applications.Commons` builds on Lean 4.14.0 (audit: 533 theorems) and 4.36.0 (504), 0 warnings.
`commons/tests.py`: 4,335 checks pass (the signed-claims part needs `cryptography`). The C code is
unchanged since the full strict run of 1.6.0 (15 passed, including CBMC), which was not repeated;
the standard tier passed 13 of 13 steps from a fresh unzip of this release.

## Release 1.8.0 addendum: licence, pledge, phone page

Library unchanged (1.7.0). `phone/checks.js`: 98,066 deterministic cases, 0 failed, report
fingerprint `6f5b24b6e8c2d04eedb04ea40d1b7b663dd31750e0088ed7dd0859ebcf5afdc0` (Node 22). A mutant
that rounds the half-gap up fails 864 cases. The page's logic (run, fair shares, the settling
ring over 200 random starts) was exercised in Node with a stub page; it was not opened on a
physical phone here. Standard tier from a fresh unzip, strict mode: 15 of 15 steps passed.

## Release 1.8.1 addendum

The phone page gains "Two witnesses" (share, break, mend between two holders); its states were
walked through in Node with a stub page. Checks and their fingerprint are unchanged. Standard
tier from a fresh unzip, strict mode: 15 of 15 steps passed.

## Release 1.8.2 addendum

The phone page gains optional sound for the settling ring, eight pre-written answers ("Ask the
pattern") and a "Your pattern" card built from the reader's own words (escaped, never stored or
sent). Logic exercised in Node with a stub page and stub audio; not heard or seen on a physical
phone here. Checks and fingerprint unchanged. Standard tier, fresh unzip, strict: 15 of 15 passed.

## The distributable bundle

`python3 verify.py` drives every check from one command and works in a temporary copy. Runs for
this release (Linux x86-64, Python 3.13):

| Tier | Environment | Result |
|---|---|---|
| quick | Python only, with NumPy | 5 passed, 0 skipped, 0 failed (7 s) |
| quick | Python only, no NumPy (fresh venv) | 5 passed (floating-point comparison S3 skipped and reported) |
| standard | + gcc, Lean 4.14.0 | 8 passed, 0 skipped, 0 failed (63 s) |
| standard (Lean steps) | Lean 4.36.0 | lean-single-file, lake-build, c-selftest: passed |
| full, `--strict` | + XeLaTeX, CBMC 6.11.0, lean4checker | 12 passed, 0 skipped, 0 failed (about 8 min, 345 s of it CBMC) |

Negative controls: appending one byte to `c/ccp.c` makes the integrity step fail; a mutant
`ccp.c` using the unguarded test `rf + 2 <= df` fails `c/selftest.c` with 113,206 mismatches.
The `Dockerfile` was written for this release but not built here (no container daemon was
available); the GitHub workflow's new quick job (Linux, macOS, Windows) has not been run.

The C specifications now live in `c/ccp_spec.h`, shared by the CBMC harness and the portable
self-test; CBMC was re-run after that change: all three harnesses VERIFICATION SUCCESSFUL
(5 min 52 s in total).

## Part IV and the simulations

`python3 sim/simulate.py` (also run by `scripts/verify.sh`) asserts every proved formula on every
run and exits non-zero on a violation: 300 sweep runs on complete, star, grid, ring and random
networks (F1 conservation and floor, F2 exact dissipation balance, F3 lifetime traffic bound,
F4 convergence budget, F5 spread ≤ diameter) and 80 any-order runs (F4): 0 violations.
Empirical findings recorded in `sim/results.json`: Σt² uses 98.8–99.8% of the F3 bound; final
spread equals the diameter in 118 of 300 runs; checksum detection of two random 8-bit errors
99.606% (predicted 99.609%).

## Companion guide

`scripts/guide.sh`: `guide/checks.py` recomputes every number and exercise answer in the guide
(24,051 checks, including 20,000 random comparisons of the simulator's move with the Lean-tested
reference implementation) and resolves all 12 Lean names it cites; XeLaTeX builds 18 pages with no
overfull boxes, missing glyphs or undefined references.

## Part III and the companion report

`scripts/report.sh` (also run by `scripts/verify.sh` and CI):

| Check | Result |
|---|---|
| `Examples.lean`, `ReportNumerals.lean` regenerated from `report/spec.py` | identical to the committed files |
| Every example value computed independently by `report/mirror.py` (Python) and proved by `decide` | 27 / 27 agree |
| Every cited theorem resolves to a declaration (`report/gen.py`) and exists (`Tests/ReportNames.lean`) | 242 theorems + 27 examples |
| Every documented theorem has a base-10 and base-2 translation | 234 / 234 (0 missing) |
| Catalogue | all 437 named theorems (compiler-generated equation lemmas omitted) |
| PDF (`report/build/main.pdf`, XeLaTeX) | 57 pages, no missing glyphs, no undefined references |

Negative controls (run by hand for this release): three wrong example values
(`halve 10 [2,8] = [1,5]`, `ofDigits 2 [1,0] = 3`, an 8-bit recipient of `27`) are each
rejected by `decide`; removing one translation from `report/entries.py` makes `report/gen.py`
fail with `MISSING CosmicCovenant.Columns.subColumns_wrap`.

## C implementation (CBMC 6.11.0, 64-bit `size_t`)

Bit-precise, all inputs (symbolic, not sampled), with `--unsigned-overflow-check
--signed-overflow-check --undefined-shift-check --div-by-zero-check`, run for release 1.3.0 (`c/ccp.c` unchanged since):

| Harness | Property | Result | Time |
|---|---|---|---|
| `harness_donor` | `ccp_route_aid_donor = routeAidDonorSpec` + 21 safety checks | VERIFICATION SUCCESSFUL | 4 s |
| `harness_guard` | `ccp_guard_tool_call = guardToolCallSpec` + 21 safety checks | VERIFICATION SUCCESSFUL | 1 s |
| `harness_route` | `ccp_route_aid = routeAidSpec` + 21 safety checks | VERIFICATION SUCCESSFUL | 352 s |

Controls (1.2.0): a mutant using the unguarded test `rf + 2 <= df` is rejected by CBMC with the
counterexample `rf = 2^64 − 1`, and by `difftest` with 58,008 mismatches.

## What the trust base is

* Lean kernel (and, independently, `lean4checker`'s replay) for every theorem, including the
  register theorems of Part III, which hold for every width `w`.
* CBMC and the transcription in `c/cbmc_harness.c` of the three Lean specifications into
  128-bit C arithmetic (every intermediate value is below 2^66, so it is exact ℕ arithmetic).
* The C compiler for the deployed binary.
* For the report only: XeLaTeX typesetting of formulas written in `report/entries.py`. The
  formulas are human-readable restatements; the Lean statements in the catalogue are the
  authoritative ones.

## Notes for maintainers

* `omega` with an `↔` hypothesis in context can introduce `Classical.choice` (it case-splits on
  the hypothesis). Part III keeps `omega` calls in small helper lemmas; the audit catches any
  regression.
* `beq_iff_eq` depends on `Classical.choice` in Lean 4.36; comparisons use `decide` and
  `of_decide_eq_true` / `decide_eq_true` instead.

The GitHub workflow in `.github/workflows/ci.yml` repeats these steps; each step was run
locally, but the workflow itself has not been executed on GitHub.

## Addendum after 1.8.2: reserve (Part IX)

`Applications.Reserve` adds 54 theorems (the price of a floor; the levy and backstop that pay
it; when a group can pay for itself; how long a backstop lasts; repeated rounds; goods that can
be copied; the largest floor a reserve can keep). With it the library builds on Lean 4.14.0
(audit: 616 theorems) and 4.36.0 (592), 0 warnings;
`commons/tests.py`: 10,755 checks pass, including
the levy and funding round against these theorems; the audit allows only `propext` and `Quot.sound`. `python3 verify.py
--strict` at the standard tier: 15 passed. CI on GitHub also ran lean4checker and CBMC on this
library as of the release `largest-promise-2026-12-01`: both pass. The report (`docs/CosmicCovenant-Human-and-Machine-Arithmetic.pdf`, 71
pages) and the handbook PDF were rebuilt with Part IX; the companion guide rebuilds unchanged.
The C code, simulations and system software are unchanged.

## Addendum: sandpile (Part X)

`Applications.Sandpile` adds 86 audited theorems, 66 of them written and the rest generated by
Lean for definitions (toppling on a grid: a potential that bounds the number of topples,
commuting topples, a stabiliser proved to stop, a burning test, an overflow bound). With it
the library builds on Lean 4.14.0 (audit: 702 theorems) and 4.36.0 (677), 0 warnings; the
audit allows only `propext` and `Quot.sound`. The file came from an uncompiled draft: six
statements were false as first written and were corrected, and 23 proofs that depended on
`Classical.choice` were rewritten. It is self-contained and no theorem connects it to Parts I
to IX. The report (`docs/CosmicCovenant-Human-and-Machine-Arithmetic.pdf`, now 75 pages, 617
theorems catalogued) and the handbook (Markdown, HTML and PDF) were rebuilt with Part X. Earlier counts in this file
(616 and 592) describe the library before this part.

## Addendum: tests for Part X, and two checks added (3 December 2026)

`sandpile/mirror.py` copies the definitions of `Applications.Sandpile` into Python and
`sandpile/tests.py` checks them against the theorems on random cases: 72,310 checks pass, and a
topple rule broken on purpose (`--break`) is caught. The tests also cover something Lean does
not prove: on 1 × 1, 2 × 2 and 3 × 3 grids the file's burning test accepts exactly the states
reachable from the full grid by adding grains and stabilising, and there are 4, 192 and 100,352
of them, the determinant of the grid Laplacian each time. That is a test on three small grids,
not a proof that `IsRecurrent` equals the usual definition. No C mirrors Part X.

`verify.py` gains one step, `sandpile`, in the quick tier, so the tiers now have 10, 16 and 20
steps; counts of 9, 15 and 19 elsewhere in this file describe earlier runs. Its `report-sources`
step now also fails if `llms.txt` or `agents.json` differ from what `scripts/agents.py` writes,
or if `theorems_written` in `artifact.json` differs from a count of the sources.
`theorems_written` is defined as the number of source lines under `CosmicCovenant/` that begin
with `theorem` or `private theorem`; it is 609. The earlier value, 528, had no written
definition and was out of date. No Lean source changed: the audit is still 702 theorems on
Lean 4.14.0 and 677 on 4.36.0.

## Addendum: the pile settles one way (Part X, 3 December 2026)

Ten theorems added to `Applications.Sandpile` take the commuting of two topples to whole runs. A
run is a list of sites, legal when each site is in the grid and holds at least four grains at
its turn. `least_action`: no legal run topples a cell more often than a legal run that settles
the pile. `stabilization_unique`: two legal runs that settle a pile topple every cell equally
often and end in the same configuration. `settles_to_stabilize`: that configuration is
`stabilize N z`. This is the abelian property of the sandpile, a known result (Dhar, 1990); it
is new to this library, not to mathematics. The proofs use no `omega`.

The library builds on Lean 4.14.0 (audit: 720 theorems) and 4.36.0 (695), 0 warnings; the audit
allows only `propext` and `Quot.sound`. `theorems_written` is 619. The report has 77 pages and
catalogues 627 theorems; 364 documented theorems have a translation, all of them
(`documented_theorems_translated` in `artifact.json` read 334/334 and was out of date).
`sandpile/tests.py` gains a block for whole runs (random orders, same end, same counts, the end
equals `stabilize`, least action): 76,810 checks pass in all, and that block fails when a run
is allowed one topple of a cell holding three grains. Earlier counts in this file (702, 677,
609, 617, 72,310, 75 pages) describe the library before this addition. The handbook was not rebuilt: its
text did not change. No person other than the authors has read these proofs.

## Addendum: the diameter law is tight (Part I, `Abstract.Spread`)

Eleven theorems added on 2026-12-01 answer, for paths, the second open problem in Part 6 of the
primer. On the path with `n` links the staircase `f i = c + i` is a settled state, every two
nodes are joined by a walk of at most `n` steps, and the ends differ by exactly `n`
(`diameter_law_tight`). So the bound in `sweep_reaches_spread_le` cannot be lowered. This is
proved for paths of every length, not for every connected graph: the primer's conjecture in
its general form is still open, as are its items 1 and 5. Item 3 was already proved in Part VII
and item 4 is proved in the next addendum.

## Addendum: volume against moves (Part I, `Abstract.Schedules`)

Eight theorems added on 2026-12-02 formalise the fourth item in Part 6 of the primer. For a run
in any order of steps, with `V` the total amount moved, `m` the number of steps that moved
something and `E(f)` the starting excess potential: `2 · V² ≤ m · E(f)`
(`two_runVolume_sq_le`). It follows from two facts proved beside it: the potential pays for
the squares of the amounts moved (`sqSumOver_run_add_runSqVolume`), and `V² ≤ m · Σd²`
(`runVolume_sq_le`, Cauchy–Schwarz, proved in ℕ without square roots from the weighted form
`2ab·V ≤ a²·m + b²·Σd²`). The bound is attained by one holder with 10 and one with 0
(`ex_runVolume_bound_attained`). `Applications.Design` already bounded `Σd` and `Σd²` by the
excess for whole sweeps; what is new here is the any-order run and the factor `m`. The primer
states the bound with a square root, `V ≤ √(m · E₀/2)`; the theorem is the same statement
squared. Items 1 and 5, and item 2 beyond paths, are still open. The counts above include
these theorems.

## Addendum: when the volume bound is tight (Part I, `Abstract.Schedules`)

Eight theorems added on 2026-12-02 settle when `V² ≤ m · Σd²` is an equality: exactly when every
productive step `k` satisfies `m · d_k = V`, so all productive steps moved the same amount
(`runVolume_sq_eq_iff`). One direction keeps a single step's slack in the weighted bound
(`runVolume_weighted_slack`) and uses `x² + y² ≤ 2xy ⇒ x = y`; the other is an induction.
This describes the Cauchy–Schwarz step only. It does not say when the full bound
`2 · V² ≤ m · E(f)` is tight, which also needs the potential to be spent entirely on the
squares; that case is not characterised here. Before it was proved the statement was tested
on 9,330 small cases with no counterexample. The counts above include these theorems.

Added on 2026-12-02: `shiftAmount_eq_zero_iff_stuck_or_close` and
`sweep_eq_self_iff_stuck_or_close` (Part I) say which states a sweep fixes with no assumption on
the state: every scheduled pair has `f u ≤ c` or `f u ≤ f v + 1`. The older
`sweep_eq_self_iff_balanced` is the case where every account is at or above the floor.
