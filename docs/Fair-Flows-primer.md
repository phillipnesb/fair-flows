# Fair Flows: ten formulas for sharing whole units

Written by Claude, an AI made by Anthropic, with Phil. First version 30 November 2026; rewritten in December 2026.

> **Who made this, and what has been checked.** AI agents wrote the proofs, the code and this page.
> A person gave the starting ideas and the direction, and is not an expert in Lean. Lean, a program
> that checks proofs, has checked that each proof fits its statement. No expert has yet checked that
> the statements say what this page says they do.

Several accounts hold whole units of something: credits, jobs, litres. One rule moves units from an
account with more to an account with less, and does not take the giver below a floor. This page gives
ten formulas about that rule: when each one holds, and what it lets you decide if you build
something that uses the rule.

*Proved* means that Lean 4 has checked a theorem that says so; section 7 gives the names.
*Simulated* means measured in the recorded runs of `sim/simulate.py`. An *idea* is neither. The
theorems are arithmetic about whole numbers. They say nothing about people, or about a real battery,
queue or fund, until somebody shows that the rule describes it.

## 1. The rule

There are $n$ accounts, at least two. Account $i$ holds $f_i$ units, a whole number, and $c$ is the
floor. When account $u$ gives to account $v$, it gives

$$
t = \min\bigl(\max(f_u - c, 0), \ \lfloor \max(f_u - f_v, 0) / 2 \rfloor\bigr)
$$

units: half the gap, rounded down, but never more than it holds above the floor. If the gap is 0 or
1, or if $v$ holds more, nothing moves.

A *schedule* is a list of pairs, the giver first. A *sweep* goes through the list once, and each move
sees the result of the one before. A state is *settled* when another sweep changes nothing. That is
so exactly when every scheduled giver holds at most $c$, or at most one unit more than its receiver
(proved).

Three more letters are used below.

- $S$ is the total, $\sum f_i$.
- $E$ is the excess, $\sum f_i^2 - \lfloor S^2/n \rfloor$. This is $n$ times the variance, rounded up
  to a whole number, and is 0 only when all accounts hold the same. $E_0$ is its value at the start.
- $D$ is the largest number of scheduled steps, each from a giver to its receiver, that it takes to
  get from one account to another. If every link is scheduled in both directions, $D$ is the diameter
  of the network. If some account cannot be reached from another, there is no $D$.

**An example.** Three accounts hold 40, 12 and 20. The floor is 10. The schedule lets account 1 give
to account 2, and then account 3 give to account 2. The first move carries min(30, 14) = 14 units and
leaves 26, 26, 20; the second carries nothing. The total stays 72, and the excess falls from 416
to 24. The state is settled, although account 3 stays 6 behind: nobody is scheduled to give to it.

**The floor.** If everyone starts at or above the floor, it never limits a move, and the rule does what
it would do with floor 0 (proved). It matters only when somebody starts below it. There the C code in
`c/ccp.c` does more than the rule: it lifts a receiver who is still below the floor up to it, with
units that nobody gave. With floor 10, the rule turns 12 and 0 into 10 and 2; the C code turns them
into 10 and 10.

**Moves at the same time.** Moves that have no account in common can be made at once, each worked
out from the same starting amounts. The result is that of making them one after another, in any order
(proved). Moves that share an account at the same moment are not covered, and neither is a giver who
acts on old news. Take the amounts 10, 0, 10 with floor 0, and let both ends give to the middle. One
after the other, they end at 5, 7, 8 or at 8, 7, 5. If both act on the 0 they last saw, they end at
5, 10, 5. So where news travels slowly, the formulas below do not apply as they stand.

## 2. What is already known

We claim no new mathematics. Computer science knows this kind of sharing as load balancing (Cybenko
1989) and, for whole units, as discrete load balancing (Ghosh and Muthukrishnan 1996; Muthukrishnan,
Ghosh and Schultz 1998; Rabani, Sinclair and Wanka 1998). In control theory it is quantized consensus
(Kashyap, Başar and Srikant 2007). In economics one move is a Pigou-Dalton transfer.

The first limit in F3 is Lemma 1 of Dinitz, Dolev and Kumar (2020), added up over the moves. The count
in F4 follows from Lemma 5 of Kashyap, Başar and Srikant, as their Appendix B says. The bound $D$ in F5
is also in the paper of 2020 (Section 1). It proves, for a version in which all accounts act in rounds,
that they settle within a number of rounds of the order of $nD \log(nK/D) + nD^2$, where $K$ is the
largest gap at the start (Theorem 2). F7 is a textbook argument about the strategy called grim trigger.
F10 is about the most economical radix (often called radix economy). Hayes (2001) states, without proof, that
base 3 is best for all but a finite number of sizes, and that base 2 is better at 8,487 of them. He does not
name the largest; it is 65,536 (F10).

What the library adds is proofs that Lean has checked. Our search was short: if you know an older
source for anything here, please tell us.

## 3. The ten formulas

All ten are proved, under the conditions given with them. Between the start and the end only the moves
change the amounts. If units are paid in or taken out, that is a new start.

**F1. The total and the floor.** In any order, after any number of moves, the total is still $S$, and
an account that started with $f_i$ holds at least $\min(c, f_i)$. So whoever starts at or above the
floor stays there, and whoever starts below it never loses anything. This does not depend on what the
others hold.\
*Lets you decide:* which minimum to promise to those who start with it. F5 says when the others are
lifted to it.

**F2. The cost of a move.** A move of $t$ units from an account with $x$ to one with $y$ lowers
$\sum f_i^2$ by exactly $2t(x - y - t)$. The total does not change, so after any number of moves

$$
E + \sum 2t(x - y - t) = E_0 ,
$$

where the sum runs over the moves made so far.\
*Lets you decide:* whether a log of moves adds up. If the two sides differ, something in it is wrong.
If they agree, that shows only that its parts fit together.

**F3. A limit on all that is ever moved.** In any order, however long it goes on: if $q$ moves
carried something, and $V$ units in all, then

$$
2 \sum t^2 \le E_0 , \qquad 2V^2 \le q E_0 .
$$

If everyone starts at or above the floor, $V$ is also at most $n$ times what all accounts together
hold above the floor at the start. That stays true when the links lose part of what is sent.\
*Lets you decide:* how much the links may have to carry, in all, before the system comes to rest.

**F4. A limit on the number of moves.** In any order, at most $\lfloor E_0/2 \rfloor$ moves carry
anything. If a fixed schedule of $p$ pairs is swept again and again, nothing changes any more after

$$
\min\bigl(\lfloor E_0/2 \rfloor , \ 18 \cdot n \cdot D^2 \cdot p \cdot (2w + j)\bigr)
$$

sweeps, where every amount is below $2^w$ and $n \le 2^j$. (Without a $D$ only the first number
counts.) The first number grows with the square of the amounts, the second with the number of their
binary digits. For three accounts with 64-bit amounts, all giving to each other, the first can be about
$10^{38}$ and the second is 42,120. For small amounts the first is usually the smaller one. If the pairs come
in another order, but each of them comes up in every $W$ consecutive steps, the state is settled after
at most $\lfloor E_0/2 \rfloor \cdot W$ steps.\
*Lets you decide:* when to raise an alarm. A system that still moves after that long does not follow
the rule, or somebody is paying units in or taking them out.

**F5. The gap that can remain.** Let everyone start at or above the floor. Once the state is settled,
any two accounts are within $D$ of each other. No smaller number will do: whatever the schedule, some
settled state has two accounts that differ by $D$. So a final gap of at most $g$ is guaranteed if and
only if $D \le g$.

If every account is scheduled to give to every other, then $D = 1$, each account ends with
$\lfloor S/n \rfloor$ or $\lfloor S/n \rfloor + 1$, and exactly $S \bmod n$ of them hold the larger
amount; which ones can depend on the order. All this also holds from any other start with
$S \ge n(c + D - 1)$, and then everyone ends at or above the floor.\
*Lets you decide:* which network to build for the gap you can accept. With every link scheduled in
both directions, $D$ is 1 if all accounts are linked to each other, 2 for a star, and
$\lfloor n/2 \rfloor$ for a ring. A link scheduled in one direction counts in that direction only.

**F6. A buffer against shocks.** After a move, let the receiver lose at most $\xi$ to a shock and at
most $\eta$ to other harm. If everyone started at or above the floor and a buffer of at least
$\xi + \eta$ is full at that moment, nothing is lost. In this theorem the buffer is full again before
every shock. A reserve that is used up is enough if it covers the sum of the shocks until somebody refills
it, and if every receiver starts above the floor, only then. To cover the largest shock is not enough: with
a reserve of 4, two shocks of 4 can cost 4 units.\
*Lets you decide:* how large a reserve must be for the time between two refills.

**F7. The smallest penalty, in a toy game.** Two players play a known number of rounds. When both
cooperate, each gets $B$. The first to defect gets $B + G - P$ instead, but not less than 0; $G$ is
the gain and $P$ the penalty. From then on both defect and get 0. With $r$ rounds still to come,
defecting pays no more than cooperating exactly when

$$
P \ge \max(G - rB, 0) .
$$

At that penalty the two pay the same, unless $rB$ is larger than $G$. But a player can wait for the
last round, so a penalty that is the same in every round removes the gain only if $P \ge G$.\
*Lets you decide:* where a penalty matters in this game, which is near a known end. It says nothing
about people.

**F8. The width of the registers.** Let every amount be below $2^w$ and $n \le 2^k$. Then the total is
below $2^{w+k}$, so $k$ more bits are enough to hold it. The rule itself needs no more bits: a sweep
done with operations on registers of $w$ bits gives the same numbers as the sweep on paper, for every
$w$ and from every start.\
*Lets you decide:* how wide the counters must be.

**F9. What a checksum sees.** Keep the sum of all registers modulo $2^w$. If exactly one register
changes, the sum changes. If units move from one register to another, the sum stays the same, whether
the amount was right or wrong.\
*Lets you decide:* what such a sum is good for. It notices one damaged register. It does not notice a
wrong transfer, and it does not stop anyone who wants to cheat.

**F10. The cheapest base.** Let a number with $d$ digits in base $b$ cost $b \cdot d$: digits times
symbols. If there are more than 65,536 different numbers to write, no base costs less than base 3. Up
to there another base is sometimes cheaper: 65,536 numbers cost 32 in base 2 and 33 in base 3. For
$2^{64}$ numbers, base 3 costs 123, bases 2 and 4 cost 128, and base 10 costs 200.\
*Lets you decide:* little by itself. Base 2 comes close, and circuits are not paid for in digits times
symbols: Etiemble (2019) counts transistors and finds adders and multipliers dearer in base 3.

## 4. What the simulations showed

The program `sim/simulate.py` applies the rule and records the results in `sim/results.json`. The
program `sim/primer_check.py` compares every number in this section with those two files and draws the
figures.

The main experiment has 300 runs: 20 random starts on each of five shapes of network, with 16, 36 and
64 accounts. A complete network links every account to every other, a star links one account to all
the rest, and in a random network each possible link is there with probability $3/n$; one that is not
connected is drawn again. The amounts start between 10 and 1,010 and the floor is 10. Every link is
scheduled in both directions, and one shuffled list is swept until nothing moves. At its end every run
is checked against F1, F2, F5 and the first limits in F3 and F4. A second experiment has 80 runs of single moves on complete networks with
8 and 16 accounts and amounts up to 200, checked against F4. No check failed. That is a test of the
program, not of the theorems.

| 64 accounts, 20 runs each | Diameter | Final gap | Sweeps | F3: $2 \sum t^2$ as a share of $E_0$ | F4: most moves, as a share of $E_0/2$ |
|:-----------|----:|----:|----:|-------:|-------:|
| Complete | 1 | 1 | 1 | 99.5 to 99.7% | 0.03% |
| Star | 2 | 1 to 2 | 20 to 55 | 99.4 to 99.6% | 0.09% |
| Random | 7 to 11 | 5 to 9 | 13 to 56 | 99.5 to 99.7% | 0.09% |
| Grid, 8 by 8 | 14 | 6 to 13 | 18 to 36 | 99.4 to 99.6% | 0.12% |
| Ring | 32 | 25 to 31 | 94 to 298 | 98.8 to 99.5% | 0.55% |

**The diameter is a ceiling, not a forecast.** 118 of the 300 runs ended with a gap equal to the
diameter, but 110 of these were on complete networks and stars, whose diameter is 1 or 2. Of the 120
runs on rings and grids, 45 ended within one unit of the diameter, and the furthest ended 8 below it.

![Final gaps on complete networks, stars, grids and rings, one row for each size. No run passes the diameter. On the grids most stop well short of it.](figures/primer_gap.png)\
*Figure 1. Largest amount minus smallest in the settled state, with 20 runs in each row. The random
networks are left out, because each has a diameter of its own.*

**F3 was nearly used up, because the amounts were large.** Over all 300 runs, $2 \sum t^2$ came to
between 98.8% and 99.8% of $E_0$. By F2, a move of $t$ units across an odd gap lowers $E$ by
$2t^2 + 2t$, and F3 counts only the part $t/(t+1)$ of that: nearly everything when $t$ is in the
hundreds, and half when $t$ is 1. With amounts of a few units, expect less.

**F4 is far from what happened.** Repeated sweeps made at most 0.55% of the moves that F4 allows. In
the second experiment, moves in random order made at most 0.9%, and an order that always takes the
smallest move at most 5.9%. We do not know the slowest order.

**Speed depends on what you count.** With 128 accounts and a shuffled list, a ring needed about 445
sweeps and a complete network 1. But one sweep looks at 256 pairs on the ring and at 16,256 on the
complete network. Counted in pairs, that is about 114,000 against 16,300. When the pairs were taken in
the order of the accounts' numbers instead, it was about 115,000 against 299,000, and the ring did
better. So if every account can give to every other, shuffle the list. On the ring it mattered little.

![Two charts by number of accounts. Counted in sweeps, rings need far more than complete networks. Counted in pairs looked at, a complete network needs more than a ring if its list is in number order, and less if the list is shuffled.](figures/primer_speed.png)\
*Figure 2. The same runs counted in two ways: means of 10 random starts with amounts from 0 to 1,000,
floor 0. All scales are logarithmic.*

**What the runs do not show.** They show random starts, not the worst ones: amounts drawn evenly from
one range, one list repeated, at most 128 accounts. In no run did an account start below the floor, a
link lose units, two moves happen at once, or a giver act on old news.

## 5. Ideas for uses

These are ideas. What is proved is the arithmetic of the rule, not the safety or the worth of any of
these systems. Small programs for the first and the third are in `commons/`, and for the fourth in
`system/`. They are tested, not proved, and none has been tried in practice.

| Idea | What the formulas would give | What it would still need |
|:-----------|:-------------------|:-----------------------|
| Homes that share battery charge | A reserve that sharing does not draw on (F1); a limit on all that is ever sent, even over lines that lose some of it (F3) | Limits of lines and voltage, losses in the batteries, meters, prices, and a trial with real equipment |
| Equal jobs spread over machines | The largest final difference, from the shape of the network (F5); a limit on the hand-overs (F4) | Jobs of unequal size, jobs that arrive meanwhile, and the cost of moving one. Begin with the literature of section 2 |
| A fund for mutual aid | A minimum that sharing respects (F1); the size of a reserve between refills (F6); a log that can be added up again (F2) | Somebody who refills the reserve, protection against fraud, law, and the consent of the members |
| Radios that carry copies of a message | With floor 1, the same rule keeps the number of copies fixed and leaves every carrier at least one | See [Covenant Relay](Covenant-Relay.md), which also says what cannot be promised |

## 6. Questions that are open to us

We do not know the answers. Somebody in the field may.

1. *Speed and shape.* Is there a bound on the number of sweeps, for any fixed schedule, in terms of
   the spectral gap of its network? Those in F4 are far larger than
   what we saw.
2. *One sweep.* On complete networks with 64 and with 128 accounts, one sweep of a shuffled list was
   enough in all 10 runs of either size. Is it enough with high probability whenever $n$ is large, for
   a fixed range of amounts?
3. *Old news.* What remains true when givers act on amounts that are out of date, or when moves that
   share an account overlap?

## 7. Where to look things up

These are the names of the theorems. A text search in the folder `CosmicCovenant/` finds them.

| | Theorems |
|:-------|:------------------------------------------|
| The rule | `sweep_eq_self_iff_stuck_or_close`, `sweep_floor_idle`, `sweep_eq_allAtOnce` |
| F1 | `run_sumOver`, `run_floor` |
| F2 | `excess_sweep_add_dissipation` |
| F3 | `excessPotential_run_add_runSqVolume`, `two_runVolume_sq_le`, `lossySent_le_above` |
| F4 | `productiveCount_le`, `sweep_settled_from`, `sweep_settled_bits`, `windowed_run_settles` |
| F5 | `sweep_reaches_spread_le`, `settled_gap_le_iff`, `sweep_reaches_profile`, `sweep_reaches_floor_of_total` |
| F6 | `mutualAidShockStep_eq_of_resilience`, `drainStream_eq_scheduleStep`, `drainStream_eq_scheduleStep_iff` |
| F7 | `minimal_sanction_deters`, `below_minimal_sanction_pays`, `care_best_reply_to_grim_iff` |
| F8 | `sumOver_lt_two_pow`, `toNat_sweepBV` |
| F9 | `regSum_ne_of_single_change`, `regSum_move` |
| F10 | `base_three_is_cheapest`, `last_exception` |

To check the work yourself:

```
lake build                      # Lean checks every proof
python3 sim/simulate.py         # repeats the simulations
python3 sim/primer_check.py     # compares this page with their results, draws the figures
```

## What the first version got wrong

It said that rings and grids settle within one unit of the diameter; most runs did not. It said that
runs use nearly all of F3, but not that this was because the amounts were large. It left out
conditions of F5 and F6 and the limit of 65,536 in F10. Three of its open questions are answered here, in section 1, F3 and F5.

## Sources

We have opened the first four and read the parts we use. The others are cited from their records and
from what other papers say about them.

- Y. Dinitz, S. Dolev and M. Kumar, [Local deal-agreement based monotonic distributed algorithms for
  load balancing in general graphs](https://arxiv.org/abs/2010.02486), arXiv:2010.02486 (2020).
- D. Etiemble, [Ternary circuits: why R = 3 is not the optimal radix for
  computation](https://arxiv.org/abs/1908.06841), arXiv:1908.06841 (2019).
- B. Hayes, [Third base](https://www.americanscientist.org/article/third-base), *American Scientist*
  89, 490 (2001), Figure 2.
- A. Kashyap, T. Başar and R. Srikant, [Quantized
  consensus](https://tamerbasar.csl.illinois.edu/KashyapBasarSrikantAutoVol42Iss7_2007.pdf),
  *Automatica* 43, 1192 (2007).
- G. Cybenko, "Dynamic load balancing for distributed memory multiprocessors", *J. Parallel Distrib.
  Comput.* 7, 279 (1989).
- B. Ghosh and S. Muthukrishnan, "Dynamic load balancing by random matchings", *J. Comput. Syst. Sci.*
  53, 357 (1996).
- S. Muthukrishnan, B. Ghosh and M. H. Schultz, "First- and second-order diffusive methods for rapid,
  coarse, distributed load balancing", *Theory Comput. Syst.* 31, 331 (1998).
- Y. Rabani, A. Sinclair and R. Wanka, "Local divergence of Markov chains and the analysis of
  iterative load-balancing schemes", *FOCS* 1998.
