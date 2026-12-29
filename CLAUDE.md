# Working in this repository

This file is for any AI model or person who picks the work up cold. It says how to change
the project without breaking its checks. It is a procedure, not a claim: the proofs and
`verify.py` are what count.

## First

1. Read `START_HERE.md`, then `VERIFICATION.md`.
2. Run `python3 verify.py`. The proofs are checked on your machine only if its last line says VERIFIED;
   with `--strict` that also means that no step was skipped.
3. What a reader needs is here: `START_HERE.md` and `VERIFICATION.md`.

## Rules

- No `sorry`, no `native_decide`, no new axioms. The audit allows only `propext` and `Quot.sound`. The one exception is
  `Review/Sandpile/Challenge.lean`, which states five claims with `sorry` on purpose; `Solution.lean` beside it proves them.
- Claims follow proofs. If a proof weakens, the wording in `README.md`, `docs/HANDBOOK.md` and
  `report/entries.py` weakens in the same commit.
- Say what is known already, and by whom, from sources that somebody has looked up. Say which were not opened.
- The library builds on Lean 4.14.0 and 4.36.0 with no errors and no warnings.
- Python that mirrors a theorem has randomised tests in its `tests.py`. Break it once on purpose
  and confirm the test fails.
- Before a commit, build from scratch (`rm -rf .lake/build && lake build`): an incremental build can miss an `example` with `sorry`, or a file that nothing imports.
- Say what was not checked. A step that was skipped is reported as skipped.
- This repository is public. Keep personal details, secrets and private conversation out of it.

## Adding or changing a theorem

1. New module: import it in `CosmicCovenant.lean` and add it to `MODULE_ORDER` in `report/gen.py`.
2. Every documented theorem needs an entry in `report/entries.py` (a base-10 line and a base-2
   line). Use `\tsub` for truncated subtraction.
3. `bash scripts/refresh.sh` (build, declaration dump, coverage, single-file version, manifest).
4. Build once on the other Lean version in a copy: write `leanprover/lean4:v4.36.0` into
   `lean-toolchain` there and run `lake build`.
5. Update the theorem counts in `artifact.json`, `README.md`, `START_HERE.md` and `VERIFICATION.md` from
   the audit line (`audited declarations: N theorems`). Run `scripts/refresh.sh` again: the
   manifest covers those files too.
6. If a definition or theorem of the sandpile changed: `lake build Review`, and run the comparator as the README says.
   No step of `verify.py` does this.
7. If the report should show the change: `bash scripts/report.sh`, copy `report/build/main.pdf`
   to `docs/CosmicCovenant-Human-and-Machine-Arithmetic.pdf`, then `scripts/refresh.sh`. The guide: `bash scripts/guide.sh`, copied to
   `docs/Reading-Fair-Flows-Companion-Guide.pdf`. The handbook and the two papers: `bash scripts/pages.sh`.
8. Copy the tracked files to an empty directory and run `python3 verify.py --strict` there.

Any change to a tracked file, a workflow file included, needs `scripts/refresh.sh` afterwards:
the integrity step compares every file with `MANIFEST.sha256`.

## Proofs that hold on both Lean versions

- Use the library's `if_pos'` and `if_neg'` (in `Algebra`), not `if_pos` and `if_neg`.
- Prefer `by_cases` on a condition over `repeat' split` on `if ¬ p then … else …`.
- `omega` is linear and treats products, `if` terms and function applications as atoms. Expand
  products with `Nat.add_mul`, `Nat.mul_add`, `Nat.mul_comm` first, and hand it the facts it needs.
- `simp` and `omega` on an `iff` can bring in `Classical.choice`. Use `constructor` and prove
  each direction.
- When `omega` or `decide` refuses a goal, test the statement on a small case before repairing
  the proof. The statement may be false.
