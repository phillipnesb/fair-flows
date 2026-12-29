# Check It Yourself: a six-session course on sharing whole units

> AI agents (Claude, made by Anthropic) wrote the proofs, the code and this course; a person gave the ideas
> and the direction. No expert has checked that the pages describe the theorems rightly. That is one
> reason to check for yourself.

For a study group, a class or one curious person. Each session takes about an hour, needs only
pencil and paper for the first half, and ends at a computer. The aim is that
nobody has to take the results on trust. Reading for each session is in
[Reading Fair Flows](Reading-Fair-Flows-Companion-Guide.pdf) (the guide) and the [handbook](HANDBOOK.md).

| Session | Question | By hand | On the computer |
|---|---|---|---|
| 1. The move | What does one move do? | Accounts 0, 1 and 2 hold (40, 12, 20) and the floor is 10. Do the move from 0 to 1. Why does nothing then move from 2 to 1? | `python3 commons/covenant_commons.py shares 72 a b c` |
| 2. Why it stops | Can sharing go on forever? | Compute Q and E before and after. Show that each move that carries something lowers Q by at least 2 (guide, section 4) | `python3 sim/simulate.py` and read the violations count |
| 3. Where it ends | Who ends with what? | Share 4 units among 3 people in two different orders. What is the same? | `python3 commons/tests.py core` |
| 4. Machines | Why do computers get arithmetic wrong, and when don't they? | Compute 12 - 40 in 8 bits. Evaluate both guards from guide exercise 5.2 | `cc -O2 -o selftest c/selftest.c c/ccp.c && ./selftest` |
| 5. Losses and limits | What changes when a line leaks? | Send 14 units over a line that loses 1 in 7. Write the ledger: after + lost = before | Read `Commons.lossy_ledger` in `CosmicCovenant/Applications/Commons.lean` |
| 6. Trust | How can strangers agree on what happened? | Two people sign different counts for the same site. What can an outsider conclude? What if one person signs two counts? | `python3 commons/tests.py`, then `python3 verify.py` with Lean installed. Does it say VERIFIED, and what does that not tell you? |

## Notes for whoever leads

- Let people be wrong first. Session 3 works best if the two orders are done by different people
  who then discover their answers differ, and then discover what does not.
- Keep the labels honest. Say "proved", "tested", "simulated" or "a guess" every time.
- Session 6 is about limits as much as power: signatures show who said what, not what is true on
  the ground.
- Answers to the guide's exercises are at the back of the guide.

## A final exercise

Pick something your group actually shares: a budget, a tool library, a water tank. Decide what
the floor should be and who must never be drawn on. Write the rule down. Then ask what the
mathematics does not cover in your case. That list is the real work.
