# The Covenant Pledge

**This is not a licence and adds no condition to one.** The work is free for any use (see
`LICENSE`). The pledge is a voluntary promise that people who build on the work may choose to
make, and a way to sign it in public. It does not check whether anyone keeps it.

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

It uses the signed-claims tool of this library.

- **Making it.** Sign a claim with the tools in `commons/covenant_claims.py`:
  site = the name of your project, metric = `covenant-pledge`, period = the version you are
  releasing, value = `1`. Publish the signed claim and your public key with your release.
- **Witnessing it.** Anyone can run `assess_claims` on published pledge claims. One signer is
  "unverifiable": a promise nobody else has vouched for. Two or more different keys that agree make
  it "verified". That counts keys, not people: one person can make two, so ask who holds them.
- **Breaking it.** If a signer signs `0` for the same project and version after signing `1`, or
  another signer disputes the claim, anyone who holds both claims gets "contradicted". Nothing is
  recorded when a pledge is broken quietly or a claim is taken down.
- **The words.** This file and `LICENSE` are listed in `MANIFEST.sha256`. That catches damage, not a
  forger: whoever changes a file can write a new manifest. Only a signed release tag can show that
  these are the words released.

## What it cannot do

It cannot make anyone keep a promise, and it has no legal force. It shows which keys
promised, vouched and disputed. Judging whether the dispute is fair remains a human job.
