---
title: "Cosmic Covenant 1.8.2 — Handbook"
subtitle: "One reference for everything in the bundle: what it is, what is proved, how to run it, and where it stops"
date: "30 November 2026"
---

# 1. What this is

Cosmic Covenant is a machine-checked theory of sharing a conserved resource fairly and safely,
plus working software built on it. Everything rests on one rule, the *guarded move*: a holder
with more gives half the difference to a holder with less, but never drops below a floor.

    t = min(x - c, hg(x, y))        hg(x, y) = (x - y) div 2  if y + 2 <= x,  else 0

From that rule the Lean 4 library proves conservation, a guaranteed minimum, convergence, where
the system settles, and that fixed-width machine arithmetic never overflows. The software then
uses the same rule three times: to share processor credits between tasks (the kernel), to share
copies of a message between radios (the relay and messenger), and as the yardstick an observer
checks traffic against (the witness).

**One command verifies the bundle:** `python3 verify.py` (Section 10).

**Why it exists.** Sharing goes wrong in familiar ways: someone is drained, something is quietly
skimmed, nobody can check. The aim here is modest and concrete: rules for sharing whose promises
can be checked by anyone, and tools small enough to read in an afternoon.

## How much to trust each part

Every claim in this bundle carries one of four labels.

| Label | Meaning |
|---|---|
| Proved | A Lean theorem, checked by the Lean kernel, using only the axioms `propext` and `Quot.sound` |
| Tested | Asserted by code on every verification run; failures stop the run |
| Simulated | Measured in a model with stated assumptions; not a field measurement |
| Speculative | An idea or application that has not been tested |

# 2. Map of the bundle

| Part | Where | What it is | Status |
|------|-------|------------|------|
| I Abstract core | `Abstract/` | The mathematics of the guarded move | Proved |
| II Protocol | `Protocol/` | The same results in protocol vocabulary; the care game | Proved |
| III Representations | `Representations/` | Base-10 by hand, base-2 by circuit, w-bit registers | Proved |
| IV Design formulas | `Applications/Design` | Dissipation law, traffic bound, minimal sanction, sizing, checksum | Proved |
| V Relay | `Applications/Relay` | Store-and-forward messaging with a copy budget | Proved rules; simulated performance |
| VI System rules | `Applications/System` | The rules the software below must obey | Proved |
| VII Parallel moves | `Applications/Parallel` | Moves on disjoint pairs commute | Proved |
| VIII Commons | `Applications/Commons` | Lossy transfers; protected accounts | Proved |
| IX Reserve | `Applications/Reserve` | What a floor costs when someone starts below it, and who pays | Proved |
| X Sandpile | `Applications/Sandpile` | Toppling on a grid always stops, in any order, without overflow | Proved; stands apart from I to IX |
| Commons toolkit | `commons/` | Fair shares, pool, microgrid, steward, funding the floor, signed claims | Tested against IV, VIII and IX |
| Kernel | `system/` kernel | Deterministic task kernel with conserved credits and capabilities | Tested against VI |
| Messenger | `system/` messenger | Encrypted messaging, signed copy grants, Kind Delivery | Tested against V and VI |
| Witness | `system/` witness | Observer-independent assessment of relay traffic | Tested against V and VI |
| C implementation | `c/` | Reference C code for the guarded move | Proved equal to the Lean specification by CBMC |

Lean paths are under `CosmicCovenant/`; the relay simulation is `sim/relay_sim.py`.

Documents in `docs/`: the primer *Fair Flows* (start here for ideas), the companion guide (for
students), *Human and Machine Arithmetic* (every theorem in base 10 and base 2), *Covenant Relay*
(the messaging protocol), and this handbook.

# 3. The mathematics in one page

For amounts f = (f1, ..., fn), let S be the total, Q the sum of squares, and E = Q - (S*S div n).
E is n times the variance up to rounding; it is 0 only when everyone holds the same.

| Result | Statement | Lean name |
|----|--------|----------|
| Conservation | S never changes | `sweep_sumOver` |
| Floor | nobody at or above c is pushed below c | `sweep_lower_bound` |
| Descent | each productive move lowers Q and E by at least 2 | `guardedShift_drop_or_eq` |
| Exact ledger | E after k rounds + dissipation = E at the start | `excess_iter_add_epochDissipation` |
| Clock | at most E div 2 productive moves, in any order | `productiveCount_le` |
| Equilibrium | settled exactly when every scheduled pair is within 1 | `sweep_eq_self_iff_balanced` |
| Profile | complete schedule: everyone ends at S div n or S div n + 1 | `sweep_reaches_profile` |
| Diameter law | final spread is at most the network diameter | `sweep_reaches_spread_le` |
| No overflow | register arithmetic equals exact arithmetic at every width | `Machine.toNat_sweepBV` |
| Checksum | a single changed register always changes the wrap-around sum | `regSum_ne_of_single_change` |
| Minimal sanction | penalty S - r*B (truncated at 0) deters, nothing smaller does | `minimal_sanction_deters` |
| Parallel moves | moves on disjoint pairs give the same result in either order | `Parallel.guardedShift_comm` |

Running example used throughout: (40, 12, 20) with floor 10 becomes (26, 26, 20); the total stays
72 and E falls from 416 to 24.

# 4. The kernel

**Purpose.** A small operating-system core that people's programs and autonomous agents can use
the same way, on any machine that runs Python 3. It is a kernel core, not a full operating
system: it has no device drivers, file system or hardware boot. It runs as a library on a host.

**Design.**

- *Tasks* are Python generators. A task asks for a service by yielding a request:
  `('send', cap, msg)`, `('recv',)`, `('spawn', fn, name)`, `('give', cap, to_cap)`, `('yield',)`.
- *Capabilities* are unforgeable tokens. A task can only send to a mailbox it holds a
  capability for. There is no global namespace to abuse; authority is passed explicitly.
- *Credits.* Every step costs one credit. Spent credits return to a pool. At the start of each
  epoch the pool and all tasks are rebalanced with the guarded move over every pair.
- *Determinism.* Integers only, no clock, no randomness, no threads. The same inputs give the
  same run everywhere.
- *Log.* Every event is appended to a hash-chained log. Two observers who compare one hash know
  they saw the same history. Observers can attach *taps* that receive each record.

**Guarantees.**

| Guarantee | Basis |
|---|---|
| The credit total never changes | Proved: `System.rebalance_conserves`; asserted every epoch |
| Rebalancing never pushes an account below the floor | Proved: `System.rebalance_floor` |
| Every task starts each epoch with S div n or S div n + 1 credits: no starvation, even beside a task that never yields | Proved: `System.rebalance_fair`; tested |
| A send without a valid capability is denied and logged | Tested (forged and non-capability values) |
| Same inputs, same log hash | Tested |

**Use.**

```python
from covenant_kernel import Kernel
def hello(me):
    yield ('yield',)
k = Kernel(total_credits=100)
k.spawn(hello, 'hello')
print(k.run())          # the log hash
```

**Limits.** Python generators share one address space, so isolation relies on tasks using only
the request interface; a hostile Python task can break out. Real isolation needs a host
mechanism (processes, WebAssembly, a hypervisor). The kernel code itself is tested, not proved.

# 5. The relay

**Problem.** Today's LoRa mesh radios deliver a message only if a chain of radios is in range
when it is sent.

**Rule.** If the normal flood is not acknowledged, the sender stores the message with a budget
of 8 copies. A holder with x copies meeting a device with y copies grants
t = min(x - 1, hg(x, y)) and keeps the rest. A holder in range of the destination delivers.

| Guarantee | Lean name |
|---|---|
| Never more than 8 copies in the network, in any order of meetings | `Relay.copies_conserved` |
| A holder never gives away its last copy | `Relay.holders_keep_copies` |
| At most (L*L - L*L div n) div 2 hand-overs per message | `Relay.handoffs_le` |
| Wrap-around sequence numbers compare correctly within half their range | `Relay.seqLt_of_lt` |

**Simulated performance** (model: devices walking in 100 square km, 1.5 km radio range, no
collisions): the relay delivered all 2,400 messages within 6 hours; flooding at the default hop
limit delivered 13 to 63 percent. The cost is delay: a median of 55 minutes with 10 devices.
These numbers are a model, not a field test. Details: `docs/Covenant-Relay.pdf`.

# 6. The messenger

**Security.** The messenger uses only standard primitives from the widely used `cryptography`
package: Ed25519 signatures, X25519 key agreement, HKDF-SHA256 and ChaCha20-Poly1305. A message
is encrypted to the recipient with a fresh one-time key and signed by the sender. Relays carry
ciphertext only.

What is new is that **every copy grant is signed**. A grant states the giver, the receiver, a
per-message grant number, how many copies the giver has received and given so far, and the
amount. This closes the gap noted in the relay design: a relay can no longer lie about its copy
count without producing signed evidence against itself (Section 7).

**Kind Delivery.** These are the "empathetic" rules. They are protocol rules that protect the
people at both ends, each enforced in code and tested.

| Rule | What it means in practice |
|---|---|
| Honest status | "Delivered" appears only after the recipient's signed acknowledgement verifies. A forged or third-party acknowledgement changes nothing. Otherwise the status is queued, carried or expired |
| Honest estimates | Delivery estimates come from the recorded simulation and are labelled as a model; outside the simulated range the answer is "unknown" rather than a guess |
| Quiet hours | Non-urgent messages wait silently during the recipient's quiet hours |
| Urgency is a budget | Each sender has a small number of urgent tokens per recipient per day, so "urgent" cannot override quiet hours without limit; tokens are conserved |
| Consent | Read receipts are sent only if the recipient has turned them on |

**Limits.** No forward secrecy beyond the one-time sender key: if a recipient's long-term key
is stolen, past messages to them can be read. No group messaging. No key-verification ceremony
is provided; users must confirm public keys out of band. The code has **not had an independent
security review** and should not protect anything important until it has.

# 7. The witness

**Purpose.** A lightweight agent that reads relay traffic and tells any independent observer
which claims are verified, unverifiable or contradicted.

**What it judges.** Protocol claims that signed frames can settle: who granted what, whether the
proved copy rules were followed, whether a message was really delivered. It does **not** judge
whether the content of a message is true; content is encrypted and outside its reach.

**Why any observer can rely on it.**

- The report is a pure function of the *set* of validly signed frames. Order and duplicates do
  not matter; there is no clock, randomness or hidden state.
- Two observers with the same frames produce byte-identical reports, shown by one hash.
- Verdicts rest only on signatures and arithmetic that anyone can re-check.
- "Contradicted" is a proof: signed statements that cannot all be true. It survives any further
  evidence. A frame with a bad signature proves nothing about the person it names, so it is
  ignored and only counted.

**Checks on each grant** (the two inequalities are theorems `System.grant_keeps_one` and
`System.grant_le_half_gap`): the amount is at least 1; the giver keeps one copy; the grant does
not pass the midpoint; the giver's holding does not exceed the message budget; grant numbers are
not reused; later grants do not reuse earlier copies.

| Verdict | Meaning |
|---|---|
| verified | Every observed claim is signed, follows the rules and is backed by observed frames |
| unverifiable | Nothing contradicts, but backing frames were not observed |
| contradicted | Signed frames break a proved rule or conflict with each other |

**Tested attacks, all detected:** double-spending a grant number, giving away the last copy,
passing the midpoint, claiming more copies than the budget, reusing copies in a later grant, and
an origin budget above the cap. Each stays contradicted when other honest frames are added or
removed.

**Use.** `python3 system/covenant_witness.py < frames.jsonl` prints the report. Inside the
kernel, attach it as a tap. Use it only on traffic you operate or are authorised to observe.

**Limits.** It cannot see what it was not shown: a cheat whose conflicting frames are never
observed together is "unverifiable", not "contradicted". Colluding devices that never publish
conflicting frames are not detected.

# 8. Design formulas for builders

| Formula | Use |
|---|---|
| F1 Conservation and floor | Promise participants a guaranteed minimum |
| F2 Dissipation law: E(k) + D(k) = E(0) | Audit progress step by step |
| F3 Traffic bound: 2*sum(t) <= 2*sum(t*t) <= E(0) | Cap the lifetime cost of balancing; simulations use 98.8 to 99.8 percent of the squared bound |
| F4 Clock: productive moves <= E(0) div 2 | Worst-case settling budget in any order |
| F5 Diameter law: spread <= diameter | Choose a network shape for a target equality |
| F6 Resilience: buffer >= worst shock + worst harm | Size reserves so shocks cost nothing |
| F7 Minimal sanction: P = S - r*B | Concentrate enforcement at the end of an interaction |
| F8 Register sizing: n <= 2^k values below 2^w total below 2^(w+k) | Size accumulators |
| F9 Checksum integrity | Detect any single-register error with one w-bit sum |
| F10 Radix economy | Base 3 is the cheapest integer base by digit cost (standard result) |

F1 to F9 are proved; F10 is standard mathematics checked numerically.

# 9. The commons toolkit

`commons/covenant_commons.py` turns the formulas into small tools for sharing real things. Each
is deterministic, uses whole numbers only, and is tested against a theorem on every run.

| Tool | What it does | Rests on |
|---|---|---|
| `fair_shares` | Divides a budget: everyone gets S div n or one more, exactly S mod n people get the extra | `System.rebalance_fair` |
| `Pool` | Mutual-aid pool: protected minimum, reserve rule, sanction schedule, hash-chained ledger, checksum, exact energy audit | F1, F2, F6, F7, F9 |
| `Microgrid` | Battery sharing over lines that lose part of what is sent; every home keeps its reserve; ledger `after + lost = before` | `Commons.lossy_ledger`, `lossy_floor`, `lossy_pair_descent` |
| `Steward` | A commons with an ecosystem share that no trade can lower | `Commons.protected_never_decreases` |
| `largest_floor` | The greatest floor a reserve pays in full: a promise too large for the reserve can be restated at this size and kept | `Reserve.largest_kept_floor`, `next_floor_breaks` |
| `spread` | A good that can be copied (a message, a method, a proof): everyone copies from one holder, who keeps what it had | `Reserve.spread_floor_iff`, `spread_self` |
| `shortfall`, `levy`, `fund` | What a floor costs when someone starts below it: a levy in proportion to what each holds above the floor, then an outside backstop; no payer goes below the floor | `Reserve.levy_le_excess`, `fund_floor`, `fund_ledger`, `backstopDraw_le` |
| `reserve_needed`, `minimal_sanction`, `max_final_gap` | The sizing formulas F6, F7 and F5 | Part IV |
| `covenant_claims.py` | Signed measurements (trees planted, hectares protected): verified with two agreeing signers, contradicted when a signer signs two values or signers disagree, otherwise unverifiable; the same report for every observer | Witness pattern, Section 7 |

Try it: `python3 commons/covenant_commons.py shares 100 ana ben chi`.

**New proofs behind it (Part VIII).** With lossy transfers the total is no longer conserved, but
the ledger is exact, the floor still holds, and every productive move still lowers the pair's
energy, so sharing still settles. An account that is never scheduled as a giver never decreases.

**Limits.** These are reference implementations of the arithmetic. A real microgrid has power
electronics, safety limits and tariffs; a real pool has law and fraud; a real commons has
measurement problems and politics. The claims tool cannot detect measurers who collude. Nothing
here has been piloted.

**On a phone.** `phone/covenant-pocket-witness.html` is one self-contained page for any browser,
offline. It re-implements the rules in JavaScript, tests them on about 98,000 fixed cases, and
shows a report fingerprint that is the same on every device. It also shares units fairly,
fingerprints a download, and draws the rule settling a ring of holders. It samples cases; it
does not run the proofs.

A six-session study course, `docs/COURSE.md`, walks a group through checking the mathematics
themselves.

# 10. Verifying the bundle

```
python3 verify.py                 # everything this machine has tools for
python3 verify.py --tier quick    # Python only
python3 verify.py --tier full     # adds difftest, independent replay, PDFs, CBMC
python3 verify.py --strict        # treat a missing tool as a failure
```

Each step reports PASS, SKIP (tool missing, with the reason) or FAIL, and the run writes
`verify-report.json`. Work happens in a temporary copy; the bundle is never modified.

| Step | Tier | Needs | What it establishes |
|---|---|---|---|
| integrity | quick | Python | Every file matches `MANIFEST.sha256` |
| report-sources | quick | Python | Generated Lean examples and the description for software agents match their sources; the count of written theorems matches |
| coverage | quick | Python | Every documented theorem has a base-10 and base-2 reading; every cited name exists |
| simulations | quick | Python | 380 runs, no proved formula violated, results reproduce |
| relay-simulation | quick | Python | 2,400 messages, relay invariants hold, results reproduce |
| system-kernel | quick | Python | Kernel is deterministic, conserving, fair and capability-safe |
| commons | quick | Python | Fair shares, pool, lossy microgrid and steward obey the proved rules |
| phone-page | quick | Python | The phone page embeds the current checks; licence and pledge present |
| guide-numbers | quick | Python | Every number and exercise answer in the guide |
| sandpile | quick | Python | A Python copy of Part X obeys its theorems on random cases; its burning test picks the reachable states on grids up to 3 × 3 (tested, not proved) |
| system-messaging | standard | `cryptography` | Encryption, Kind Delivery, witness verdicts and attack detection |
| commons-claims | standard | `cryptography` | Signed measurement claims: verdicts and observer-independence |
| phone-checks | standard | Node.js | The phone checks pass and reproduce their fingerprint |
| c-selftest | standard | C compiler | C code equals the specification on 11.2 million cases |
| lean-single-file | standard | Lean | The whole library checks from one file |
| lake-build | standard | Lean | Library, tests and the axiom audit, with no warnings |
| difftest | full | Lean + C | Compiled C against Lean on 10.4 million cases |
| lean4checker | full | lean4checker | Independent replay of every proof |
| pdfs | full | XeLaTeX | The report and guide rebuild cleanly |
| cbmc | full | CBMC | C equals the specification for all 64-bit inputs |

Lean is installed by `elan`, which reads the pinned version from `lean-toolchain`. A `Dockerfile`
describes a complete environment.

# 11. What is not claimed

- **No faster-than-light or "non-local" communication.** Every message here travels by ordinary
  radio at ordinary speeds; the relay trades delay for delivery.
- **Proofs cover the definitions as written.** Whether those definitions model a real grid, pool
  or radio network is a judgement, not a theorem. The proofs cover one transfer at a time, and
  simultaneous transfers on disjoint pairs (Part VII). Lossy transfers have a ledger, a floor and
  pair-level descent (Part VIII) but no convergence bound yet. Simultaneous transfers that share a
  holder are outside the proofs.
- **The floor is a promise, not a consequence of sharing.** Every floor theorem assumes everyone
  starts at or above the floor. Part IX proves that sharing alone cannot create a floor and that
  the shortfall is the exact amount a reserve must pay. The reserve is filled by a levy in
  proportion to what each account holds above the floor, then by an outside backstop. Where the
  backstop comes from is not modelled; only how long a given backstop lasts. (Two different
  things are called a reserve here: the shock buffer of formula F6 and the `Pool` tool, and the
  payer of the floor in Part IX.)
- **Simulations are models.** No number in this bundle was measured on real radios.
- **The system software is tested, not proved.** The kernel, messenger and witness are checked
  against the proved rules on thousands of randomised cases; their code is not itself verified.
- **Security is unreviewed.** Standard primitives are used, but the protocol and code have had
  no independent review.
- **Not run here:** the Dockerfile has not been built. The GitHub workflow now runs on every
  push, on Linux, Windows and macOS; the phone page has still not been opened on a physical phone.
- **Licence.** The work is released under CC0-1.0 (`LICENSE`), a public-domain dedication: free
  for any use, and no one claims ownership. The person releasing it should confirm that grant;
  the file is not legal advice. `PLEDGE.md` is voluntary and has no legal force.

# 12. Glossary

| Term | Meaning |
|---|---|
| Guarded move | Give min(x - c, half the gap); the one rule everything uses |
| Floor | The guaranteed minimum; no move takes a giver below it |
| Sweep | One pass of guarded moves over a schedule of pairs |
| Excess E | Sum of squares minus S*S div n; a whole-number measure of inequality |
| Capability | An unforgeable token that grants the right to send to one mailbox |
| Credit | The kernel's unit of processor time; conserved |
| Grant | A signed hand-over of message copies from one device to another |
| Copy budget | The cap (8) on copies of one message in the network |
| Witness | The agent that classifies observed claims as verified, unverifiable or contradicted |
| Kind Delivery | The messenger's honesty, quiet-hours, urgency-budget and consent rules |
| Axiom audit | The build step that fails if any theorem uses an axiom beyond `propext` and `Quot.sound` |
