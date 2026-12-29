# Fair Flows: Lean 4 theorems about sharing whole units above a floor

This is a library of theorems, checked by Lean 4 with no other library, about one rule: whoever holds
more gives half the difference, rounded down, to someone who holds less, but never goes below a floor to
do it. A second, separate part is about the sandpile of Bak, Tang and Wiesenfeld. With the theorems come
example programs that use the rule, simulations and explanations; the Lean library is named
`CosmicCovenant`.

**Who made this.** AI agents (Claude, made by Anthropic) wrote the proofs, the code and these pages over
many sessions. Phil, who is not an expert in Lean, gave the ideas, the questions and the direction; some
early ideas and drafts also came from conversations with other AI tools ([more](START_HERE.md)).

**What has been checked.** Lean checks that each proof fits its statement. It does not check that these
pages describe the statements rightly, and no expert has checked that yet. If you find a sentence that says
more than its theorem, please open an issue.

## What is known already

We claim no new mathematics. The rule is studied as discrete load balancing (Ghosh and Muthukrishnan 1996;
Rabani, Sinclair and Wanka 1998) and as quantized consensus (Kashyap, Başar and Srikant 2007); in economics
one move is a Pigou-Dalton transfer. Bounds logarithmic in the amounts are known for related rules (Nedić
et al. 2009; Dinitz, Dolev and Kumar 2020). Halving the copies of a message, when the other device has none,
is binary spray and wait (Spyropoulos, Psounis and Raghavendra 2005 and 2008), and what one copy can promise is
in Ramanathan, Basu and Krishnan (2007). That a sandpile settles in one way goes back to Dhar (1990) and to
Björner, Lovász and Shor (1991). That the burning test finds the recurrent piles is due to Dhar (1990) and to Majumdar and Dhar
(1992). Bou-Rabee's [laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean) (Lean 4
with Mathlib) has machine-checked proofs of these sandpile facts for wide classes of directed graphs. Our
search was short, and some of these papers we know only from others that cite them
([which](START_HERE.md#3-what-each-check-shows)). The headers of the main Lean files give the sources in detail.

## The main results

Accounts `1 … n` hold whole numbers with total `S`, and `c` is the floor. `E = Σf² − ⌊S²/n⌋` measures how
uneven the start is. A *sweep* makes the moves of a fixed list of pairs, giver first, one after another.
*Settled* means that another sweep changes nothing.

**Sharing** (`Abstract`)

- **Total and floor.** In any order of moves the total stays `S`, and an account that starts with `x` never
  holds less than `min(c, x)`: `run_sumOver`, `run_floor`.
- **It stops.** In any order at most `⌊E/2⌋` moves carry anything: `productiveCount_le`.
- **It stops sooner for large amounts.** If chains of at most `D` scheduled pairs lead from every account to
  every other, `p` pairs are listed, all amounts are below `2^w` and `n ≤ 2^j`, the state is settled after
  `18·n·D²·p·(2w + j)` sweeps: `sweep_settled_bits`.
- **Where it stops.** A state is settled exactly when every scheduled giver holds at most `c`, or at most one
  unit more than its receiver: `sweep_eq_self_iff_stuck_or_close`.
- **Every pair scheduled, in both directions.** If `n·c ≤ S`, after `⌊E/2⌋` sweeps every account holds
  `⌊S/n⌋` or one more, and exactly `S mod n` hold one more: `sweep_reaches_profile`. Sweeps bring everyone to the floor if and only if
  `n·c ≤ S`: `sweep_reaches_floor_iff`.
- **Only some pairs scheduled.** Let chains of at most `D` scheduled pairs, each from giver to receiver, lead from
  every account to every other. From a start at or above the floor, the final gap is at most `D`:
  `sweep_reaches_spread_le`. If no smaller `D` will do for the chains, none will do for the gap: some settled state
  has a gap of `D` (`settled_gap_le_iff`).
- **Losses on the way.** If transfers lose any part of what is sent, all that is ever sent is still at most
  `n` times what the accounts held above the floor at the start: `Commons.lossySent_le_above`.
- **Registers.** A sweep written with `w`-bit register operations gives the same numbers as the sweep on whole
  numbers, for every `w` and every start: `Machine.toNat_sweepBV`.

**Passing on copies of a message** (`Applications/Relay`, `Applications/Timetable`)

- Let a rule see all meetings so far but none to come, and let at most `L` devices hold the message at a time.
  Among `L + 2` devices or more, some list of `L + 1` meetings defeats it, although a chain of meetings led to
  the addressee: `limited_copies_miss`.
- Among at most `L + 1` devices, with `L ≥ 1`, some such rule never misses: `small_group_misses_nobody`. With
  the meetings known ahead, one copy is enough wherever a chain of meetings leads: `one_copy_iff`.

**The sandpile on an `N × N` grid** (`Applications/Sandpile…`)

A cell with four grains or more may topple, one grain to each side; a run is *legal* if every topple in it is allowed
when its turn comes.

- From `G` grains no legal run has more than `G(N + 1)²/8` topples: `legal_run_length_le`.
- Two legal runs that settle the same pile topple every cell equally often and end alike:
  `Sandpile.stabilization_unique`, and `Sandpile.Graph.stabilization_unique` for any set of sites.
- With no grains counted off the grid, a pile passes Dhar's burning test if and only if it is recurrent,
  that is, stable and able to come back from wherever dropping grains and settling can lead: `burning_iff_recurrent`.
- If a legal run after adding grains gives the same pile back, nothing was added or at least `4N` grains were:
  `returns_gain`. We did not find this stated elsewhere; it is a short step from known lemmas.

**Base 3**

- If a number with `d` digits in base `b` costs `b·d`, then for writing more than 65,536 different numbers no
  base costs less than base 3: `base_three_is_cheapest`. Hayes (2001) states without proof that this holds for
  all but finitely many sizes.

The [handbook](docs/HANDBOOK.md) lists the rest: a two-player game, who pays for a floor, moves at the same time,
arithmetic by hand.

## What is not proved

- **Nothing about the world.** The theorems are arithmetic on whole numbers. They prove nothing about people,
  policy, economics, security or the behaviour of any AI system. Words such as *care*, *dignity* and *mutual aid*
  in the Lean files are names for terms in inequalities.
- **Reaching the floor when only some pairs are scheduled.** With chains of at most `D` pairs as above, we prove that
  sweeps bring everyone to the floor if `S` is at least `n·(c + D − 1)` (`sweep_reaches_floor_of_total`). With fewer
  than `n·c` units somebody stays below it. Between the two we have no theorem. If everyone starts at or above the
  floor, it never limits a move (`sweep_floor_idle`).
- **Which account gets the extra unit.** That can depend on the order of the moves.
- **Overlapping moves.** Moves at the same moment are covered only if they share no account
  (`sweep_eq_allAtOnce`). A giver who acts on old news is not covered.
- **The programs.** No theorem is about the C file `c/ccp.c` or the Python programs. The C file is tested against the
  Lean definitions on 10.4 million cases, and the model checker CBMC finds it equal, for all 64-bit inputs, to a copy
  of those definitions written in C by hand. For a receiver below the floor it does more than the rule: it lifts it
  to the floor with units that nobody gave.
- **The simulations** are models with stated assumptions. Nothing here has been tried on real radios, batteries or
  funds, and the programs that use cryptography have had no security review.

## Check it

```sh
python3 verify.py
```

This needs Python 3.8 or later, and [elan](https://github.com/leanprover/elan) for Lean. It says `VERIFIED` only if Lean
checked every proof on your machine and the axiom audit passed; the steps it skipped are named. To run Lean alone, use
`lake build`.

For the sandpile there is one page to read, [Review/Sandpile/Challenge.lean](Review/Sandpile/Challenge.lean): the
definitions and five claims. On Linux, with `bubblewrap` and Lean 4.36.0 installed
(`elan toolchain install leanprover/lean4:v4.36.0`), this checks that the library proves exactly those. It changes no
file of the bundle:

```sh
elan run leanprover/lean4:v4.36.0 lake comparator --config Review/Sandpile/comparator.json --paranoid
```

The library builds with Lean 4.14.0 and 4.36.0. Every declaration depends at most on the axioms `propext` and
`Quot.sound`, and a build from scratch fails otherwise. The audit counts 1063 theorems and
627 definitions on 4.14.0, and 1719 and 915 on 4.36.0; that includes tests and what Lean generates.
821 theorems are written in the source; 48 of them keep former names and 42 are worked examples.

## Where to go next

| | |
|---|---|
| [START_HERE.md](START_HERE.md) | How to read, run and check everything, and what is in each folder |
| [docs/Fair-Flows-primer.md](docs/Fair-Flows-primer.md) | The rule in ten formulas, with their conditions |
| [docs/Covenant-Relay.md](docs/Covenant-Relay.md) | What a relay with a limited number of copies can and cannot promise |
| [docs/HANDBOOK.md](docs/HANDBOOK.md) | One reference for the theorems and the programs |
| [VERIFICATION.md](VERIFICATION.md) | The record of checks |

Everything is dedicated to the public domain under CC0-1.0 ([LICENSE](LICENSE)).
