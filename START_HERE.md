# Fair Flows — start here

Machine-checked theorems about one rule for moving whole units between accounts, and about the sandpile, with example
programs that use the rule, simulations and explanations. The Lean library is named `CosmicCovenant`. The results, and
what is known already, are in [README.md](README.md).

**Who made this.** It took an open house. The first ideas and drafts grew in conversations with several AI tools: DuckDuckGo's free assistant (Duck.ai), Google's Gemini, and Qwen, from Alibaba Cloud, running on a phone. Other free, public AI tools helped along the way. No record was kept of which tool wrote which early line. The proofs, code and documents as they stand were written by Claude, an AI system made by Anthropic, across conversations with Phil, who gave the starting ideas and patterns, the questions and the direction, and made the decisions. He is not an expert in Lean, and no expert has checked this work yet. Lean checks that the proofs fit their statements; it does not check that these pages describe the statements rightly. Nothing here should be trusted because of who wrote it: run the check below, and read the statements.

## 1. Read

| File | What it is |
|---|---|
| [README.md](README.md) | What is proved, what is known, what is not proved |
| [docs/Fair-Flows-primer.md](docs/Fair-Flows-primer.md) ([PDF](docs/Fair-Flows-primer.pdf)) | The rule in ten formulas, each with its conditions; simulations; ideas for uses |
| [docs/Covenant-Relay.md](docs/Covenant-Relay.md) ([PDF](docs/Covenant-Relay.pdf)) | Passing on a few copies of a message: what is proved for it, what is proved against it, a simulation |
| [docs/HANDBOOK.md](docs/HANDBOOK.md) ([PDF](docs/HANDBOOK.pdf), [web page](docs/HANDBOOK.html)) | The reference: every part, the programs, how to run them, where they stop |
| [Reading Fair Flows](docs/Reading-Fair-Flows-Companion-Guide.pdf) | A guide to the primer for students, with proof sketches and exercises |
| [Human and Machine Arithmetic](docs/CosmicCovenant-Human-and-Machine-Arithmetic.pdf) | 393 documented theorems, each in base 10 and base 2, and a catalogue of 824 Lean statements: the 806 public theorems, 17 conditions that are fields of structures, and one lemma that Lean generates |
| [docs/COURSE.md](docs/COURSE.md) | Six sessions for checking the mathematics yourself |
| [VERIFICATION.md](VERIFICATION.md) | The record of checks |

In the report, a base-2 line is a reading of the statement; only where it names a Lean theorem is the register version
proved.

**On a phone:** open `phone/covenant-pocket-witness.html` in a browser. It needs no network. It tries the rules on
98,066 fixed cases, shares units among names, shows the SHA-256 of a file, and draws the rule at work. It samples cases;
it does not run the proofs.

**Not part of the mathematics:** the [gallery](gallery/README.md) of pictures and sound, and
[docs/PATTERN.md](docs/PATTERN.md), a note that Claude wrote about how it works. Nobody else has signed that note, so by
this project's own rule every claim in it is unverifiable.

## 2. Check — one command

```sh
python3 verify.py            # or ./verify.sh, or on Windows: py verify.py
```

Python 3.8 or later starts it. It runs the steps of the chosen tier that this machine has tools for, in a temporary copy, prints PASS, SKIP or
FAIL for each, and writes `verify-report.json`. The last line is the verdict:

| Verdict | Exit status | Meaning |
|---|---|---|
| VERIFIED | 0 | No step failed, and Lean checked every proof here and the axiom audit passed. Skipped steps are named |
| NOT VERIFIED | 3 | No step failed, but the Lean build did not run. The quick tier can end no better |
| FAILED | 1 | A step failed or, with `--strict`, was skipped |

| Tier | Command | Needs | What it adds |
|---|---|---|---|
| quick | `python3 verify.py --tier quick` | Python | File hashes, generated files in step with their sources, both simulations again, tests of the kernel, the commons tools and the sandpile copy, the numbers of the guide |
| standard | `python3 verify.py` | + elan (Lean), a 64-bit C compiler; Node.js and the Python package `cryptography` for some steps | Lean on every module with the axiom audit; the library as one file; the C code against a C copy of the Lean definitions on 11.2 million cases; tests of the messenger, the witness and the signed claims |
| full | `python3 verify.py --tier full` | + CBMC, XeLaTeX and matplotlib, lean4checker, a Lean 4.36.0 or later, bubblewrap | The C code against the Lean definitions themselves on 10.4 million cases; CBMC for all 64-bit inputs; a second pass through Lean's own kernel; other checkers, two of them not by the makers of Lean; the PDFs |

`--strict` counts a skipped step as a failure; `--list` shows every step and what it needs. Lean comes with
[elan](https://github.com/leanprover/elan), which reads `lean-toolchain` and fetches Lean 4.14.0. The library is also
built with Lean 4.36.0. With Docker, `docker build -t cosmic-covenant .` and then `docker run --rm cosmic-covenant` runs
the full tier without the steps lean4checker and other-checkers, and without CBMC unless the image is built with
`--build-arg WITH_CBMC=1`. Nobody has built the container yet.

## 3. What each check shows

* **Lean**: every proof fits its statement, and rests on no axioms beyond `propext` and `Quot.sound`. A build from
  scratch fails otherwise.
* **C**: CBMC finds `c/ccp.c` equal, for all 64-bit inputs, to `c/ccp_spec.h`, a copy of the Lean definitions made in C by
  hand. `DiffTest.lean` compares the C code with the Lean definitions themselves, on a sample.
* **Report and guide**: the report's worked examples, the binary numerals its source prints and every theorem name it
  cites are checked; so are the guide's numbers. Its decimal numerals and the prose are not.
* **File hashes**: `MANIFEST.sha256` catches damage, not a forger, who could write a new manifest. Only a signed release tag
  can show that these are the files that were released.

What nobody has checked: whether the definitions model anything real, and whether these pages say what the theorems say.

**Sources that we did not open.** What the pages and the Lean files say of these comes from works that cite them, or
from their abstracts:

* *Sandpile:* Bak, Tang and Wiesenfeld (1987); Tardos (1988); Dhar (1990); Björner, Lovász and Shor (1991); Björner and
  Lovász (1992); Majumdar and Dhar (1992); van den Heuvel (2001).
* *Sharing:* Cybenko (1989); Ghosh and Muthukrishnan (1996); Muthukrishnan, Ghosh and Schultz (1998); Rabani, Sinclair
  and Wanka (1998).
* *Relay:* Yao (1977); the paper of 2005 on spray and wait (we read the one of 2008). The relay page lists the web pages
  that it could not open.
* *Game and floor:* Luce and Raiffa (1957); Friedman (1971); Anand (1977); Kakwani (1977); Foster, Greer and Thorbecke
  (1984); Bernheim and Stark (1988).

**Witness key.** `WITNESS.pub` is the public half of a signing key held by Phil; its fingerprint is
`SHA256:vrZQVy1HA22sKEL6u1Zk24GvHtnZB17q4+iKht36N5A`. A release tag signed with it can be checked by anyone:
`git -c gpg.ssh.allowedSignersFile=allowed_signers tag -v <tag>`. A good signature shows that the
holder of that key made the tag. It says nothing about whether the proofs are right: `verify.py`
does that. This key replaced an earlier one on 2026-12-02 (fingerprint
`SHA256:wRuQP6SC/OkzzGC3e7GwoHzq/tZIJ4fYBgoM4uHIpho`), which signed nothing. Releases up to
`every-fixed-point-2026-12-02` are not signed.

**Licence:** `LICENSE` (CC0-1.0, a public-domain dedication): free for any use, no conditions. `PLEDGE.md` is a voluntary
promise, not a condition.

## 4. What is where

```
CosmicCovenant/            the Lean library: Algebra, Abstract (Part I), Protocol (II), Representations (III),
                           Applications (IV Design, V Relay and Timetable, VI System, VII Parallel,
                           VIII Commons, IX Reserve, X the four Sandpile files)
CosmicCovenant_all.lean    the library and its tests as one file
Tests/                     tests in Lean, checks of the report, the axiom audit
c/                         ccp.c, ccp_spec.h (the Lean definitions in C, by hand), selftest.c, cbmc_harness.c
Review/Sandpile/           Challenge.lean (one page: definitions and five claims), Solution.lean, comparator.json
DiffTest.lean              the C code against the Lean definitions (lake build difftest)
sim/                       simulate.py, relay_sim.py, their results, and checks of the numbers in the two papers
commons/                   covenant_commons.py (shares, pool, microgrid, steward), covenant_claims.py, tests.py
system/                    covenant_kernel.py, covenant_messenger.py, covenant_witness.py, tests.py
sandpile/                  mirror.py (the definitions of Part X in Python), tests.py
report/  guide/            sources of the report and the guide
phone/                     the phone page, its checks and build.py
docs/  gallery/            the documents; pictures and sound
scripts/                   build scripts
verify.py  verify.sh  Dockerfile  artifact.json  MANIFEST.sha256  llms.txt  agents.json
LICENSE  PLEDGE.md  WITNESS.pub  allowed_signers  CLAUDE.md (how to change the project)
```
