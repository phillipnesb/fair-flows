---
title: "Fair Flows — Handbook"
subtitle: "One reference for the library and its programs: what is proved, how to run it, and where it stops"
date: "29 December 2026"
---

# 1. What this is

> **Who made this, and what has been checked.** AI agents (Claude, made by Anthropic) wrote the proofs,
> the code and this page. A person gave the ideas, the questions and the direction, and is not an expert
> in Lean. Lean has checked that each proof fits its statement. No expert has yet checked that the
> statements say what this page says they do.

This is a Lean 4 library of theorems about one rule for sharing whole units, the *guarded move*, with
example programs that use it. A holder with more gives half the difference, rounded down, to a holder
with less, but never goes below a floor to do so.

    t = min(max(x - c, 0), hg(x, y))        hg(x, y) = (x - y) div 2  if y + 2 <= x,  else 0

The library proves that the total stays the same, that nobody at or above the floor is taken below it,
that the moves come to an end, and what the amounts then look like. It also proves that a move worked
out in fixed-width registers gives the same numbers. The programs use the rule to share processor
credits between tasks (the kernel), to share copies of a message between devices (the relay and the
messenger), and to check signed statements about such copies (the witness). A separate part, Part X, is
about the sandpile. Most of this mathematics is known; Section 11 says under what names.

**One command:** `python3 verify.py` runs the standard checks: the Python tests, the C self-test and Lean.
`--tier full` adds five more. It says VERIFIED only if Lean checked the proofs (Section 10).

## How much to trust each part

The tables of this handbook use these labels.

| Label | Meaning |
|---|---|
| Proved | A Lean theorem, checked by the Lean kernel, using only the axioms `propext` and `Quot.sound` |
| Tested | Checked by a program on many cases; not proved |
| Simulated | Measured in a model with stated assumptions; not a field measurement |
| Speculative | An idea or application that has not been tested |

# 2. Map of the bundle

| Part | Where | What it is | Status |
|------|-------|------------|------|
| I Abstract core | `Abstract/` | The mathematics of the guarded move; base 3 (`Radix`) | Proved |
| II Protocol | `Protocol/` | The same results in the words of mutual aid; shocks and reserves; a two-player game, which no theorem connects with the rule | Proved |
| III Representations | `Representations/` | Base-10 by hand, base-2 by circuit, w-bit registers | Proved |
| IV Design formulas | `Applications/Design` | Dissipation law, traffic bound, least sanction, sizing, checksum | Proved |
| V Relay | `Applications/Relay`, `Applications/Timetable` | Counting the copies of a message; what a relay can promise with and without a timetable | Proved; performance simulated |
| VI System rules | `Applications/System` | The rules that the programs below are tested against | Proved |
| VII Parallel moves | `Applications/Parallel` | Pairs that share no holder may move all at once | Proved |
| VIII Commons | `Applications/Commons` | Lossy transfers; protected accounts | Proved |
| IX Reserve | `Applications/Reserve` | What it costs to lift everyone to a floor, and who pays | Proved |
| X Sandpile | `Applications/Sandpile`, `SandpileRecurrence`, `SandpileReturn`, `SandpileGraph` | Toppling on a square grid stops, and the order does not matter; the burning test finds the recurrent piles; what it takes to get the same pile back | Proved; uses nothing from I to IX |
| Commons toolkit | `commons/` | Fair shares, pool, microgrid, steward, funding the floor, signed claims | Tested against I, II, IV, VI, VIII and IX |
| Kernel | `system/` kernel | Deterministic task kernel with a fixed total of credits and capabilities | Tested against VI |
| Messenger | `system/` messenger | Sealed messages, signed copy grants, Kind Delivery; a library, not an app | Tested against V and VI |
| Witness | `system/` witness | Sorts what signed relay frames say; same valid frames, same verdicts | Tested against V and VI |
| C implementation | `c/` | One move in C. Below the floor it does more than the rule: it lifts the receiver to the floor with units that nobody gave (`routeAid_pair_total_lift` says how many) | Compared with the Lean definitions by difftest, and by CBMC with a C copy of them made by hand |

Lean paths are under `CosmicCovenant/`; the relay simulation is `sim/relay_sim.py`.

Documents in `docs/`: the primer *Fair Flows* (`Fair-Flows-primer.md`, ten formulas with their
conditions), *Covenant Relay* (`Covenant-Relay.md`), the companion guide (for students), *Human and
Machine Arithmetic* (the documented theorems in base 10 and base 2), the course, and this handbook.

# 3. The mathematics in one page

For n accounts with amounts f = (f1, ..., fn), let c be the floor, S the total, Q the sum of squares, and
E = Q - (S\*S div n). E is n times the variance, rounded up; it is 0 only when everyone holds the same
(`excessPotential_eq_zero_iff`). A *schedule* is a list of pairs, giver first; a *sweep* goes through it
once; *settled* means that another sweep changes nothing.

| Result | Statement | Lean name |
|----|--------|----------|
| Conservation | S never changes | `sweep_sumOver` |
| Floor | an account that starts with x never holds less than min(c, x), whatever the others hold | `sweep_floor` |
| Descent | a move that carries something lowers Q by at least 2 | `guardedShift_drop_or_eq` |
| Exact ledger | E after k sweeps + dissipation = E at the start | `excess_iter_add_epochDissipation` |
| Clock | at most E div 2 moves carry anything, in any order | `productiveCount_le` |
| Logarithmic clock | if chains of at most D scheduled pairs join every two accounts, a schedule of p pairs has settled after 18\*n\*D\*D\*p\*(2w + j) sweeps, for amounts below 2^w and n <= 2^j | `sweep_settled_bits` |
| Settled | settled exactly when every scheduled giver holds at most c, or at most 1 more than its receiver | `sweep_eq_self_iff_stuck_or_close` |
| Profile | every pair scheduled, both ways, S at least n\*c: after E div 2 sweeps everyone holds S div n or one more, and exactly S mod n hold one more | `sweep_reaches_profile` |
| Reaching the floor | every pair scheduled, both ways: sweeps bring everyone to at least c exactly when S is at least n\*c | `sweep_reaches_floor_iff` |
| Diameter law | everyone starts at or above c: the final spread is at most D, as above; with every link scheduled both ways, D is the diameter | `sweep_reaches_spread_le` |
| Registers | a sweep in w-bit register arithmetic gives the same numbers, for every w and every start | `Machine.toNat_sweepBV` |
| Checksum | changing exactly one register changes the wrap-around sum; moving units between registers does not | `regSum_ne_of_single_change`, `regSum_sweepBV` |
| Least sanction | toy game: with penalty S - r\*B (0 if negative; here S is the gain, B the benefit of a round) one defection with r rounds left pays no more than caring, and with less it pays more. To make it pay strictly less takes (S + 1) - r\*B, for B > 0. A penalty that is the same in every round must be at least S | `minimal_sanction_deters`, `below_minimal_sanction_pays`, `strict_sanction_iff`, `care_best_reply_to_grim_iff` |
| Moves at once | if no two pairs share a holder, making all moves at once gives the same as one after another | `Parallel.sweep_eq_allAtOnce` |

If everyone starts at or above the floor, the floor never limits a move and the rule is the rule with
floor 0 (`sweep_floor_idle`). It matters when someone starts below it: with floor 5, two accounts holding
3 and 0 are settled, and three apart.

Running example: (40, 12, 20) with floor 10, where the first and the third may give to the second,
becomes (26, 26, 20). The total stays 72 and E falls from 416 to 24. Nobody is scheduled to give to the
third, so it stays 6 behind.

# 4. The kernel

**Purpose.** A small task kernel in plain Python, for study. It has no device drivers, file system or
hardware boot; it runs as a library inside one Python process.

**Design.**

- *Tasks* are Python generators. A task asks for a service by yielding a request:
  `('send', cap, msg)`, `('recv',)`, `('spawn', fn, name)`, `('give', cap, to_cap)`, `('yield',)`.
- *Capabilities* are tokens that the kernel hands out, each for one mailbox. The kernel refuses a send
  unless it made the token and the task has been given it. This catches mistakes, not attacks.
- *Credits.* Every step costs one credit, however long it takes. Spent credits return to a pool. At the
  start of each epoch the pool and all tasks are rebalanced with the guarded move over every pair.
- *Determinism.* Whole numbers only, no clock, no randomness, no threads. Tasks that are themselves
  deterministic give the same run everywhere.
- *Log.* Spawns, sends (who to whom, not what), gives, exits, refusals and rebalances are logged, each
  record hashed with the one before. Observers whose last hashes agree hold the same log. Observers can
  attach *taps* that receive each record.

**What holds.** The theorems are about the rule; the program is tested.

| Statement | Basis |
|---|---|
| The number of credits never changes | Proved for the rule: `System.rebalance_conserves`; the code is tested |
| Rebalancing does not take an account that is at or above the floor below it | Proved for the rule: `System.rebalance_floor`; tested |
| If the total covers the floor for every account, each of the n accounts (the pool counts) starts an epoch with S div n or S div n + 1 credits | Proved for the rule: `System.rebalance_fair`; tested |
| If there is also at least one credit per account, every account gets one | Proved for the rule: `System.rebalance_no_starvation`. The kernel refuses a new task that the total could not cover; tested |
| A send without a capability that the task holds is refused and logged | Tested |
| Same inputs, same log hash, for deterministic tasks | Tested |

**Use.**

```python
from covenant_kernel import Kernel
def hello(me):
    yield ('yield',)
k = Kernel(total_credits=100)
k.spawn(hello, 'hello')
print(k.run())          # the log hash
```

**Limits.** A task that loops without yielding stops the whole kernel, and so does an error in a task. Tasks
share one address space with the kernel, so a hostile task can break out; real isolation needs a host
mechanism (processes, WebAssembly, a hypervisor). The code has had no security review.

# 5. The relay

**Problem.** A message has to reach somebody, and no chain of radios leads there at the moment.

**Rule.** If a flood does not arrive, the sender keeps the message with a budget of L copies, 8 in the
examples. A holder with x copies meeting a device with y copies hands over
t = min(max(x - 1, 0), hg(x, y)). A holder that meets the addressee delivers. When the other device has no
copy this is binary spray and wait (Spyropoulos, Psounis and Raghavendra 2005); between two holders that
rule does nothing and this one evens them out, and we have no sign that this helps.

| Proved about the counting | Lean name |
|---|---|
| The number of copies stays the same, in any order of meetings | `Relay.copies_conserved` |
| A meeting never takes a holder's last copy | `Relay.holders_keep_copies` |
| At most L\*(L - 1) div 2 meetings move a copy: 28 for 8 copies | `Relay.handoffs_le_choose` |
| Wrap-around sequence numbers compare correctly within half their range | `Relay.seqLt_of_lt` |

| Proved about what cannot be promised | Lean name |
|---|---|
| Among L + 2 devices or more, every rule that does not know the coming meetings and lets at most L devices hold the message can miss, although a chain of meetings led to the addressee | `Timetable.limited_copies_miss` |
| Among L + 1 devices or fewer (L at least 1), some such rule never misses | `Timetable.small_group_misses_nobody` |
| With the meetings known ahead, one copy is enough wherever a chain of meetings leads | `Timetable.one_copy_iff` |

None of these theorems models a lost transmission or a failing radio.

**Simulated performance.** In one model (devices walking in 100 square km, range 1.5 km, no collisions, no
losses) the relay delivered all 2,400 messages within six hours. Five floods in five minutes delivered 13 to
63 percent, but a sender who repeats the flood every five minutes for the same six hours delivered 95.5 to
100 percent, with 2.8 to 3.9 times as many transmissions as the relay. So what the relay saves is airtime.
What devices must send to notice each other is not counted. The price is delay: a median of 55 minutes with
10 devices. Nothing here has run on a radio. Details: `docs/Covenant-Relay.md`.

# 6. The messenger

The messenger is a small library, not an app. It seals messages, signs copy grants and decides whether a
message notifies or waits. Nothing in it carries a frame from one device to another.

**Security.** The text is encrypted to the recipient with a fresh one-time key and the frame is signed by
the sender, with Ed25519, X25519, HKDF-SHA256 and ChaCha20-Poly1305 from the `cryptography` package. The way
they are combined was made up for this library and has **had no security review**: do not
rely on it. Only the text is hidden. Whoever carries a frame can read who it is from, who it is for, its
number, its copy budget, whether it is urgent, when it expires and how long the text is. A signed grant is
also lasting evidence that two devices met.

**Copy grants.** Every hand-over of copies is signed. A grant states the giver, the receiver, a grant number,
how many copies the giver says it has received and given so far, the receiver's count as the giver was told
it, and the amount. A relay that signs two
statements which cannot both be right, or a grant that breaks a copy rule, leaves signed evidence. A relay
that claims to have received more copies than it did, up to the budget, does not (Section 7).

**Kind Delivery.** Five rules for being considerate, for the program that uses this code. Tested.

| Rule | What the code does |
|---|---|
| Honest status | A message becomes "delivered" only when an acknowledgement signed with the recipient's key arrives. Until then it is queued, carried or expired |
| Honest estimates | An estimate is a figure from the recorded simulation, labelled as simulated; for a number of devices that was not simulated the answer is "unknown" |
| Quiet hours | A message that arrives in the recipient's quiet hours is held, and handed over after they end |
| Urgency is a budget | A sender on the recipient's contact list has a few urgent tokens a day. Only an urgent message that spends one gets through in quiet hours. Other senders have none, so making new keys does not help |
| Consent | A read receipt is made only if the recipient has turned receipts on |

**Limits.** If a recipient's long-term key is stolen, past messages to them can be read. No group messages.
Users must confirm each other's public keys by another way.

# 7. The witness

**Purpose.** A program that reads signed relay frames and sorts what they say into verified, unverifiable
and contradicted.

**What it judges.** Copy grants and acknowledgements: who says they granted what, whether the grants follow
the copy rules and agree with each other, and whether the recipient's key acknowledged the message. It does
**not** judge whether a text is true; the text is encrypted.

**What an observer can rely on** (tested; a valid frame is well formed and has a good signature):

- The verdicts on messages depend only on the set of valid frames, not on their order, on repeats, on bad
  frames or on a clock. The report hash covers these verdicts, so two observers with the same valid frames
  get the same hash.
- Showing more frames never takes back "contradicted". The other two verdicts can change.

**Checks on each grant:** the amount is at least 1; the giver keeps one copy; the grant does not pass the
midpoint; the amount is the one the rule gives; the giver does not claim more copies than the budget; a grant
number is not used twice; later grants do not reuse earlier copies. That the rule keeps one copy and does not
pass the midpoint is proved (`System.grant_keeps_one`, `System.grant_le_half_gap`).

| Verdict | Meaning |
|---|---|
| verified | The message was shown, every grant shown follows the rules, and the grants shown account for the copies their givers say they received |
| unverifiable | Nothing contradicts, but the message or some of those grants were not shown |
| contradicted | A signed frame breaks a copy rule, or two signed frames cannot both be right |

**Use.** `python3 system/covenant_witness.py < frames.jsonl` prints the report. Give it
the frames themselves; the kernel's log records hold none. Use it only on traffic you operate or are authorised to observe.

**Limits.** Nobody signs for the receiver's count in a grant, so the checks on the midpoint and on the amount are
checks of the giver's own numbers. A relay that claims to have received more copies than it did, up to the budget, is
"unverifiable", exactly like one whose frames were not all shown. "Contradicted" is about the frames, not
about who is to blame: a device that truthfully signs that it broke a rule is contradicted too, and anyone
can sign a faulty grant for any message; the evidence names the key that signed. A signature shows which key
signed, and one person can hold many keys. The code has had no security review.

# 8. Design formulas for builders

These are F1 to F10 of the primer, which gives each with all its conditions.

| Formula | Use |
|---|---|
| F1 The total stays; an account that starts with x never holds less than min(c, x) | Promise a minimum to those who start with it |
| F2 Dissipation law: E(k) + D(k) = E(0) | See whether a log of moves adds up |
| F3 Traffic bound: 2\*sum(t\*t) <= E(0) | Limit all that is ever moved. Simulated runs with amounts from 10 to 1,010 used 98.8 to 99.8 percent of it; with amounts of a few units expect less |
| F4 Clock: at most E(0) div 2 moves carry anything, in any order | A limit on the number of moves, not on waiting: an order that never uses a pair never settles it |
| F5 Diameter law: if everyone starts at or above the floor and every link is scheduled both ways, the final spread is at most the diameter | Choose a network for a gap you can accept. A ceiling, not a forecast |
| F6 Buffer, for receivers that start at or above the floor: at least shock + harm, and full again at every move, hides every shock. A reserve that is used up hides the shocks if it covers their sum (`drainStream_eq_scheduleStep`); if every receiver starts above the floor, only then (`drainStream_eq_scheduleStep_iff`) | Size a reserve for the time between two refills |
| F7 Least sanction: P = S - r\*B, in a toy game | See that a penalty matters near a known end |
| F8 Register sizing: n <= 2^k values below 2^w total below 2^(w+k) | Size accumulators |
| F9 Single-change detection: one w-bit sum shows that a single register was altered | Notice one damaged register. It cannot see units moved between accounts, and it does not stop a cheat |
| F10 Most economical radix (often called radix economy): for more than 65,536 values no base costs less than base 3, counting digits times symbols | Little by itself; for some smaller sizes 2, 4 or 5 is cheaper (*High-Speed Computing Devices*, 1950; Hayes 2001) |

All ten are proved, F10 as `base_three_is_cheapest`. The uses are suggestions.

# 9. The commons toolkit

`commons/covenant_commons.py` holds small programs that apply the formulas, for study. Each is
deterministic, uses whole numbers only, and is tested.

| Tool | What it does | Rests on |
|---|---|---|
| `fair_shares` | Divides a budget: everyone gets S div n or one more, and exactly S mod n people get the extra. The order of the names decides who | `System.rebalance_fair` |
| `Pool` | Mutual-aid pool: a minimum that sharing respects, a reserve that shocks use up, a ledger that can be replayed, a checksum. A shock that the reserve cannot cover can take a member below the minimum | F1, F2, F6, F9 |
| `Microgrid` | Battery sharing over lines that lose part of what is sent; sharing never takes a home below its reserve; `after + lost = before` | `Commons.lossy_ledger`, `lossy_floor`, `lossy_pair_descent` |
| `Steward` | A commons with an ecosystem share that no trade can lower | `Commons.protected_never_decreases` |
| `largest_floor` | The greatest floor a reserve pays in full, with no levy and no sharing | `Reserve.largest_kept_floor`, `next_floor_breaks` |
| `spread` | A good that can be copied, where copying takes nothing from the giver: everyone copies from one holder | `Reserve.spread_floor_iff`, `spread_self` |
| `shortfall`, `levy`, `fund` | What it costs to lift everyone to a floor: a levy in proportion to what each holds above it, rounded down, then an outside backstop; no payer goes below the floor | `Reserve.levy_le_excess`, `fund_floor`, `fund_ledger`, `backstopDraw_le` |
| `reserve_needed`, `minimal_sanction`, `max_final_gap` | The sizing formulas F6, F7 and F5 | `Network.mutualAidShockStep_eq_of_resilience`, `Design.minimal_sanction_deters`, `sweep_reaches_spread_le` |
| `covenant_claims.py` | Signed measurements: verified when two keys agree, contradicted when one key signs two values or keys disagree, otherwise unverifiable. It counts keys, not people | Witness pattern, Section 7 |

Try it: `python3 commons/covenant_commons.py shares 100 ana ben chi`.

**Losses (Part VIII).** With lossy transfers the total is no longer kept, but what is held and what was lost
add up to what there was, and an account at or above the floor stays there. All that is ever sent is at most
n times what is held above the floor at the start (`lossySent_le_above`), so at most that many rounds ever
send anything (`busyRounds_le_above`), perhaps with much of the total lost. A sweep never lowers an account that it does
not schedule as a giver.

**Limits.** These are reference implementations of the arithmetic. A real microgrid has power
electronics, safety limits and tariffs; a real pool has law and fraud; a real commons has
measurement problems and politics. The claims tool cannot detect measurers who collude, or one person
with two keys. Nothing here has been tried in practice.

**On a phone.** `phone/covenant-pocket-witness.html` is one self-contained page for any browser,
offline. It re-implements the rules in JavaScript, tries them on 98,066 fixed cases, and
shows a report fingerprint that should be the same on every device. It also shares units fairly,
fingerprints a download, and draws the rule settling a ring of holders. It samples cases; it
does not run the proofs.

A six-session study course, `docs/COURSE.md`, walks a group through checking the mathematics
themselves.

# 10. Verifying the bundle

```
python3 verify.py                 # Python tests, the C self-test, Lean
python3 verify.py --tier quick    # Python only; Lean does not run
python3 verify.py --tier full     # adds difftest, more proof checkers, PDFs, CBMC
python3 verify.py --strict        # count a skipped step as a failure
```

Each step reports PASS, SKIP (with the reason) or FAIL, and the run writes `verify-report.json`. Work happens in
a temporary copy. The verdict is **VERIFIED** (exit status 0) only if no step failed and the step lake-build
passed; **NOT VERIFIED** (3) if nothing failed but Lean did not run; **FAILED** (1) otherwise.

| Step | Tier | Needs | What it checks |
|---|---|---|---|
| integrity | quick | Python | Every file listed in `MANIFEST.sha256` has its listed digest |
| report-sources | quick | Python | Generated Lean files, the single file and the description for software agents match their sources; the count of written theorems matches |
| coverage | quick | Python | Every documented theorem has a base-10 and a base-2 reading; every name the report cites exists |
| simulations | quick | Python | 300 sweep runs checked against F1 to F5 and 80 any-order runs against F4; results reproduce |
| relay-simulation | quick | Python | Every carried message (1,672 of 2,400) keeps the proved copy rules; results reproduce |
| system-kernel | quick | Python | Same log on every run, credits conserved, fair shares, tokens checked |
| commons | quick | Python | Tests of fair shares, pool, lossy microgrid and steward |
| phone-page | quick | Python | The phone page embeds the current checks; licence and pledge present |
| guide-numbers | quick | Python | Numbers and exercise answers of the guide |
| sandpile | quick | Python | A Python copy of Part X on random cases; the recurrent piles and their number on grids up to 3 × 3 |
| system-messaging | standard | `cryptography` | Encryption, Kind Delivery, witness verdicts, the listed attacks |
| commons-claims | standard | `cryptography` | Signed measurement claims: same verdicts for the same valid claims |
| phone-checks | standard | Node.js | The phone checks pass and reproduce their fingerprint |
| c-selftest | standard | C compiler | `c/ccp.c` agrees with `c/ccp_spec.h`, a C copy of the Lean definitions made by hand, on 11.2 million cases |
| lean-single-file | standard | Lean | The library and its tests check as one file, without the audit |
| lake-build | standard | Lean | Every module of the library and tests, and the axiom audit |
| difftest | full | Lean + C | Compiled C against the Lean definitions themselves on 10.4 million cases |
| lean4checker | full | lean4checker | Every declaration goes through Lean's own kernel a second time |
| other-checkers | full | Lean 4.36.0 or later, bubblewrap | Six checkers accept every public theorem and definition; two of them, lean4lean and nanoda, are not by the makers of Lean |
| pdfs | full | XeLaTeX | The report and the guide build without layout warnings |
| cbmc | full | CBMC | `c/ccp.c` equals `c/ccp_spec.h`, a C copy of the Lean definitions made by hand, for all 64-bit inputs |

Lean is installed by `elan`, which reads the pinned version from `lean-toolchain`. The `Dockerfile` describes
an environment for the full tier, without the tools of lean4checker and other-checkers, and with CBMC
only if it is built with `WITH_CBMC=1`.

# 11. What is not claimed

- **No new mathematics.** Sharing whole units is studied as discrete load balancing (Ghosh and Muthukrishnan
  1996; Rabani, Sinclair and Wanka 1998) and as quantized consensus (Kashyap, Başar and Srikant 2007); one move is
  a Pigou-Dalton transfer. What some accounts lack below a floor, in total, is the poverty gap of economics. The
  sandpile is by Bak, Tang and Wiesenfeld (1987) and its burning test by Dhar (1990); that the test finds the recurrent piles is due to Dhar (1990) and to Majumdar and Dhar (1992); Bou-Rabee's
  `laplacian-growth-lean` has machine-checked proofs of the main facts for wide classes of directed graphs. Our search was short; the
  headers of the Lean files name the sources we know of.
- **Nothing about the world.** The theorems are arithmetic on whole numbers. They prove nothing about people,
  policy, economics, security or the behaviour of any AI system. Whether the definitions model a real grid, pool or
  radio network is a judgement, not a theorem.
- **Simultaneous moves** are covered only if no two of them share a holder (Part VII). A giver who acts on an old
  balance is not covered.
- **A floor needs enough in total.** If every pair may share and the total is at least n*c, sharing lifts everyone
  to c. If it is less, someone stays below c however it is shared (`short_total_leaves_someone_below`), and only
  outside money can change that. If nobody is asked to give, the price is the shortfall, the sum of what each one
  lacks (`topUp_ledger`, `shortfall_least`). The levy of Part IX is in proportion to what each holds above the floor.
  When the group as a whole is short it takes all of that, and everyone ends at the floor. Because shares are rounded
  down, the backstop may have to pay up to one unit less than there are payers beyond the group's gap
  (`backstopDraw_le`). Where the backstop's money comes from is not modelled.
- **Simulations are models.** No number here was measured on real radios.
- **The programs are tested, not proved,** and those that use cryptography have had no security review.
- **Not run here:** the container of the `Dockerfile` has not been built, and the phone page has not been opened on a
  physical phone. The GitHub workflow runs on Linux, Windows and macOS.
- **Licence.** The work is released under CC0-1.0 (`LICENSE`), a public-domain dedication: free for any use. This is not
  legal advice. `PLEDGE.md` is voluntary and has no legal force.

# 12. Glossary

| Term | Meaning |
|---|---|
| Guarded move | Give min(max(x - c, 0), half the gap, rounded down) |
| Floor | A minimum c; no move takes a giver that is at or above it below it |
| Sweep | One pass of guarded moves over a schedule of pairs |
| Settled | Another sweep changes nothing: no scheduled giver above the floor holds more than 1 above its receiver; the receiver may hold any amount more |
| Complete schedule | Every ordered pair of different holders is listed |
| Fair order | Every listed pair comes up again within some fixed number W of steps; it says nothing about who ends up with how much |
| Productive move | A move that shifts at least one unit |
| Excess E | Sum of squares minus S\*S div n; a whole-number measure of how unequal the amounts are |
| Capability | A token the kernel hands out that grants the right to send to one mailbox |
| Credit | What one step of a task costs; the number of credits stays the same |
| Grant | A signed hand-over of message copies from one device to another |
| Copy budget | The number of copies a message starts with, at most 8 in the programs |
| Witness | The program that sorts signed statements as verified, unverifiable or contradicted |
| Kind Delivery | The messenger's rules on status, estimates, quiet hours, urgency and consent |
| Axiom audit | The build step that fails if any theorem uses an axiom beyond `propext` and `Quot.sound` |
