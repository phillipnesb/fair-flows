# The Covenant Pledge

**This is not a licence and adds no condition to one.** The work is free for any use (see
`LICENSE`). The pledge is a voluntary promise that people who build on the work may choose to
make, and a way for others to check whether they keep it. It applies the bundle's own rules to
the people who use it.

## The pledge

1. **Keep the floor.** I will not use this work to push anyone below the minimum they were
   promised.
2. **Conserve.** I will not skim. What my system takes in, it accounts for.
3. **Honest status.** I will not call something proved, tested or delivered when it is not. I
   will keep the labels: proved, tested, simulated, speculative.
4. **Stay checkable.** Whatever I claim about my version, I will publish a way for a stranger to
   check it.
5. **Protect what cannot speak.** Where a shared resource has a share reserved for those with no
   voice in the trade (an ecosystem, a future user), I will never schedule that share as a giver.

## How the mechanism works

A pledge is only worth what can be checked, so this one is made of the bundle's own parts.

- **Making it.** Sign a claim with the tools in `commons/covenant_claims.py`:
  site = the name of your project, metric = `covenant-pledge`, period = the version you are
  releasing, value = `1`. Publish the signed claim and your public key with your release.
- **Witnessing it.** Anyone can run `assess_claims` on published pledge claims. One signer is
  "unverifiable": a promise nobody else has vouched for. Two or more independent signers
  (for example, you and a user or auditor of your system) make it "verified".
- **Breaking it.** A pledge cannot be silently withdrawn. A signer who signs value `0` for the
  same project and version after signing `1` produces a "contradicted" verdict that every
  observer computes identically. So does a signer whose counter-claim disputes yours. The record
  of a broken pledge is as public as the pledge.
- **Integrity.** This file and `LICENSE` are listed in `MANIFEST.sha256`, so anyone can confirm
  the words they are reading are the ones released.

## What it cannot do

It cannot make anyone keep a promise, and it has no legal force. It shows who promised, who
vouched, and who disputed. Judging whether the dispute is fair remains a human job.
