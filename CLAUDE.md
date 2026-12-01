# Working in this repository

This file is for any AI model or person who picks the work up cold. It says how to change
the project without breaking its checks. It is a procedure, not a claim: the proofs and
`verify.py` are what count.

## First

1. Read `START_HERE.md`, then `VERIFICATION.md`.
2. Run `python3 verify.py --strict`. Nothing here is "verified" until that passes on your machine.
3. The decision log and current state are in `docs/STATUS.md` of the workshop repository
   `phillipnesb/ClaudePhilSandbox`. Read it before starting new work, and record new decisions there.

## Rules

- No `sorry`, no `native_decide`, no new axioms. The audit allows only `propext` and `Quot.sound`.
- Claims follow proofs. If a proof weakens, the wording in `README.md`, `docs/HANDBOOK.md` and
  `report/entries.py` weakens in the same commit.
- The library builds on Lean 4.14.0 and 4.36.0 with no errors and no warnings.
- Python that mirrors a theorem has randomised tests in its `tests.py`. Break it once on purpose
  and confirm the test fails.
- Say what was not checked. A step that was skipped is reported as skipped.
- This repository is public. Keep personal details, secrets and private conversation out of it.

## Adding or changing a theorem

1. New module: import it in `CosmicCovenant.lean` and add it to `MODULE_ORDER` in `report/gen.py`.
2. Every documented theorem needs an entry in `report/entries.py` (a base-10 line and a base-2
   line). Use `\tsub` for truncated subtraction.
3. `bash scripts/refresh.sh` (build, declaration dump, coverage, single-file version, manifest).
4. Build once on the other Lean version in a copy: write `leanprover/lean4:v4.36.0` into
   `lean-toolchain` there and run `lake build`.
5. Update the theorem counts in `artifact.json` and the addendum in `VERIFICATION.md` from the
   audit line (`audited declarations: N theorems`). Run `scripts/refresh.sh` again: the
   manifest covers those files too.
6. If the report should show the change: `bash scripts/report.sh`, copy `report/build/main.pdf`
   to `docs/CosmicCovenant-Human-and-Machine-Arithmetic.pdf`, then `scripts/refresh.sh`.
7. Copy the tracked files to an empty directory and run `python3 verify.py --strict` there.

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
