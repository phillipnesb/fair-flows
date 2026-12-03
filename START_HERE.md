# Cosmic Covenant 1.8.2 — start here

A machine-checked theory of fair, safe sharing of a conserved resource, with everything needed to
read it, run it and verify it: a Lean 4 library (Parts I–IX), a reference C implementation tied to
it, simulations, system software (a task kernel, an encrypted messenger and a traffic witness),
and documentation.

Bundle 1.8.2 contains library version 1.7.0 unchanged, plus a licence, a pledge and a page that runs on a phone.

**Added after 1.8.2 (2026-12-01): Part IX, Reserve.** What a floor costs when someone starts below it, and who pays: a levy in proportion to what each holds above the floor, then an outside backstop. It also covers goods that can be copied, which need no payer, and the largest floor a given reserve can keep in full. It is in the Lean library, the commons toolkit, `README.md`, the handbook (all three formats) and *Human and Machine Arithmetic*, both rebuilt on 2026-12-01. The primer, the companion guide and *Covenant Relay* are unchanged and do not mention it.

**Added 2026-12-03: Part X, Sandpile.** The Bak-Tang-Wiesenfeld sandpile on a grid: every run of topples stops within a proved bound, the order of topples does not matter, and no cell overflows. It is in the Lean library, `README.md`, the handbook table and *Human and Machine Arithmetic*. It stands apart from Parts I to IX: no theorem connects them. The primer, the companion guide, *Covenant Relay* and the phone page do not mention it.

**Who made this.** The proofs, code and documents were written by Claude, an AI system made by Anthropic, across conversations with Phil (witness identifier `urn:uuid:5e624260-2e0a-4b8e-b0ef-fc96babf2cb6`), who set the aims, made the decisions recorded in the project log and checked the results he could. The identifier is a random label assigned on 2026-12-02 so that this witness can be told apart from any other person of the same name. It is not a credential: anyone can copy it, and it proves nothing about who wrote or approved a file. Only a signature from a key he holds could do that. Nothing here should be trusted because of who wrote it: run the verification below.

**Witness key.** `WITNESS.pub` is the public half of a signing key held by Phil; its fingerprint is
`SHA256:vrZQVy1HA22sKEL6u1Zk24GvHtnZB17q4+iKht36N5A`. A release tag signed with it can be checked by anyone:
`git -c gpg.ssh.allowedSignersFile=allowed_signers tag -v <tag>`. A good signature shows that the
holder of that key made the tag. It says nothing about whether the proofs are right: `verify.py`
does that. This key replaced an earlier one on 2026-12-02 (fingerprint
`SHA256:wRuQP6SC/OkzzGC3e7GwoHzq/tZIJ4fYBgoM4uHIpho`), which signed nothing. Releases up to
`every-fixed-point-2026-12-02` are not signed.

**On a phone:** open `phone/covenant-pocket-witness.html` in any browser. It needs no network and no install. It tests the rules on about 98,000 cases, shares things fairly, fingerprints a download, draws the pattern, and ends with a small piece for two holders in which you can break the rule and watch a witness catch it. It can play the settling as sound, answers eight questions with replies written in advance, and helps you write down your own pattern.

**Licence:** `LICENSE` (CC0-1.0, a public-domain dedication): free for any use, no conditions, and no one claims ownership. `PLEDGE.md` is a voluntary, checkable promise for those who build on this; it is not a licence condition.

## 1. Read

| File | For whom | What it is |
|---|---|---|
| `docs/HANDBOOK.pdf` (also `.md`) | everyone | The single reference: every part, what is proved, how to run it, where it stops (10 pages) |
| `docs/Fair-Flows-primer.pdf` | everyone | The primer: ten design formulas, simulations, speculative applications (12 pages) |
| `docs/Reading-Fair-Flows-Companion-Guide.pdf` | college readers | Section-by-section explanation with context, proof sketches and exercises (18 pages) |
| `docs/CosmicCovenant-Human-and-Machine-Arithmetic.pdf` | specialists | Every theorem in base-10 and base-2 form, plus a catalogue of all 627 theorems (77 pages) |
| `docs/Covenant-Relay.pdf` | builders | Verified store-and-forward messaging for off-grid radios: protocol, proofs, simulation |
| `docs/HANDBOOK.html` | everyone | The handbook as a single web page, for machines without a PDF reader |
| `docs/PATTERN.md` | the curious | A short note on how the AI that built this works, with each claim labelled verified, unverifiable or contradicted |
| `docs/COURSE.md` | study groups | Six sessions for checking the mathematics yourself |
| `docs/Fair-Flows-primer.txt` | machines | Plain-text version of the primer |

The primer PDF is an export of a live document; its formulas appear as LaTeX source.

## 2. Verify — one command

```sh
python3 verify.py            # or ./verify.sh, or on Windows: py verify.py
```

Python 3.8+ is the only requirement. The script runs every check this machine has tools for,
reports each as PASS, SKIP (tool missing) or FAIL, writes `verify-report.json`, and exits 0 only if
nothing failed. It works in a temporary copy, so the bundle is never modified.

| Tier | Command | Needs | Checks | Time |
|---|---|---|---|---|
| quick | `python3 verify.py --tier quick` | Python 3.8+ (NumPy optional) | file integrity (SHA-256), generated sources in sync, every documented theorem translated, both simulations reproduce with 0 violations, kernel and commons tests, every number in the guide, a Python copy of the sandpile against its theorems | ~1 min |
| standard (default) | `python3 verify.py` | + 64-bit GCC or Clang, + elan (Lean) | + messenger, witness and signed-claims tests (need the Python package `cryptography`), + C equals the Lean specification on 11.2 million cases, + whole library checked from one file, + Lake build with axiom audit | ~2 min (+ first-time toolchain download) |
| full | `python3 verify.py --tier full` | + XeLaTeX, CBMC, `LEAN4CHECKER` | + 10.4M-case compiled differential test, + independent kernel replay, + PDFs rebuilt, + C proved equal to the specification for all 64-bit inputs | ~10 min |

Add `--strict` to treat missing tools as failures, `--list` to see every step and what it needs.

**Everything at once, on any machine with Docker:**

```sh
docker build -t cosmic-covenant .                 # add --build-arg WITH_CBMC=1 for the CBMC step
docker run --rm cosmic-covenant                   # runs the full tier
```

**Installing Lean** (for the standard tier): install [elan](https://github.com/leanprover/elan);
it reads `lean-toolchain` and fetches the pinned Lean 4.14.0 automatically. The library is also
tested on Lean 4.36.0.

## 3. What "verified" means here

* **Lean kernel**: every theorem is checked by Lean's kernel. A build-time audit admits only the axioms
  `propext` and `Quot.sound` (no `Classical.choice`, no `sorry`).
* **C code**: `c/ccp.c` is proved equal to the Lean specification for all 64-bit inputs by CBMC
  (`scripts/cbmc.sh`), and tested on 11.2 million boundary-biased cases by `c/selftest.c`, which
  needs nothing but a C compiler.
* **Documents**: every number printed in the companion report and the guide is recomputed and checked;
  every cited theorem name is checked to exist.
* **Integrity**: `MANIFEST.sha256` lists a SHA-256 digest for every file (`sha256sum -c MANIFEST.sha256`
  also works on Linux).

Full records: `VERIFICATION.md`. Limits: the proofs cover the definitions as written; whether they
model a real system is a judgement the documents discuss, not a theorem.

## 4. Layout

```
START_HERE.md  LICENSE  PLEDGE.md  artifact.json  MANIFEST.sha256  verify.py  verify.sh  Dockerfile
llms.txt  agents.json      a short description for software agents: facts only, no instructions
                           (written by scripts/agents.py from artifact.json)
phone/                     covenant-pocket-witness.html (open on any phone), checks.js, build.py
docs/                      the three documents (PDF) and the primer as text
CosmicCovenant/            Lean library: Algebra, Abstract (I), Protocol (II),
                           Representations (III), Applications (IV Design, V Relay, VI System, VII Parallel, VIII Commons, IX Reserve, X Sandpile)
CosmicCovenant_all.lean    the library and tests as one file: `lean CosmicCovenant_all.lean`
Tests/                     kernel tests, report checks, axiom audit
c/                         ccp.c, ccp_spec.h (the specifications in C), selftest.c, cbmc_harness.c
DiffTest.lean              compiled differential test (lake build difftest)
sim/                       simulate.py, relay_sim.py and their recorded results
commons/                   covenant_commons.py (fair shares, pool, microgrid, steward), covenant_claims.py, tests.py
system/                    covenant_kernel.py, covenant_messenger.py, covenant_witness.py, tests.py
sandpile/                  mirror.py (the definitions of Part X in Python), tests.py
report/  guide/            sources of the companion report and the guide (LaTeX + generators)
scripts/                   verify.sh (Lake pipeline), report.sh, guide.sh, cbmc.sh, amalgamate.py
README.md  VERIFICATION.md  lakefile.toml  lean-toolchain
```
