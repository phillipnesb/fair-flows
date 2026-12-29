-- Part I: abstract core
import CosmicCovenant.Algebra
import CosmicCovenant.Abstract.Quadratic
import CosmicCovenant.Abstract.Iteration
import CosmicCovenant.Abstract.Sums
import CosmicCovenant.Abstract.Shift
import CosmicCovenant.Abstract.Sweep
import CosmicCovenant.Abstract.Spread
import CosmicCovenant.Abstract.Relabel
import CosmicCovenant.Abstract.Residues
import CosmicCovenant.Abstract.Digits
import CosmicCovenant.Abstract.Schedules
import CosmicCovenant.Abstract.Profile
import CosmicCovenant.Abstract.Mean
import CosmicCovenant.Abstract.Averaging
import CosmicCovenant.Abstract.Integers
import CosmicCovenant.Abstract.LogClock
import CosmicCovenant.Abstract.Radix

-- Part II: interpretation layer
import CosmicCovenant.Protocol.Game
import CosmicCovenant.Protocol.Network
import CosmicCovenant.Protocol.Outcomes
import CosmicCovenant.Protocol.FFI
import CosmicCovenant.Protocol.Codec
import CosmicCovenant.Compat
-- Part III: human (base 10) and machine (base 2, w-bit) arithmetic
import CosmicCovenant.Representations.Numerals
import CosmicCovenant.Representations.Columns
import CosmicCovenant.Representations.Machine
import CosmicCovenant.Representations.Examples
-- Part IV: design formulas
import CosmicCovenant.Applications.Design
-- Part V: Covenant Relay (store-and-forward messaging)
import CosmicCovenant.Applications.Relay
import CosmicCovenant.Applications.Timetable
-- Part VI: rules for the kernel, messenger and witness in system/
import CosmicCovenant.Applications.System
-- Part VII: simultaneous moves on disjoint pairs
import CosmicCovenant.Applications.Parallel
-- Part VIII: lossy transfers and protected accounts
import CosmicCovenant.Applications.Commons
-- Part IX: who pays for the floor (shortfall, reserve)
import CosmicCovenant.Applications.Reserve
-- Part X: the Bak-Tang-Wiesenfeld sandpile on a square grid, the burning test, and any graph
import CosmicCovenant.Applications.Sandpile
import CosmicCovenant.Applications.SandpileRecurrence
import CosmicCovenant.Applications.SandpileReturn
import CosmicCovenant.Applications.SandpileGraph

/-!
# Sharing whole units above a floor, and the sandpile

A library in core Lean 4, without Mathlib, checked with Lean 4.14.0 and Lean 4.36.0. Its main subject
is one rule: who holds more gives half the difference, rounded down, to who holds less, but never so
much that they fall below a floor. Amounts are whole numbers. The last part is about the
Bak-Tang-Wiesenfeld sandpile.

* **Part I, the core** (`Algebra`, `Abstract`). The rule for any list of accounts, one move at a time.
  It keeps the total, it takes nobody who is at or above the floor below it, and repeated sweeps
  settle. If every pair is scheduled and the total covers the floor for everyone, the amounts end
  within one unit of each other. `Radix` stands apart: for more than 65,536 numbers no base costs less
  than base 3, if the cost is digits times symbols.
* **Part II, the words of mutual aid** (`Protocol`). The same results for agents with a floor
  (`Network`, `Outcomes`); shocks and reserves; a two-player game, which no theorem connects with the
  rule (`Game`); the rule on fixed-width words (`FFI`); bytes in base 4 (`Codec`). `Compat` keeps
  former names as deprecated aliases.
* **Part III, base 10 and base 2** (`Representations`). Numerals in any base, the methods taught at
  school for adding, subtracting and halving, and the same formulas on `w`-bit registers. `Examples`
  holds the worked examples of the report, generated from `report/spec.py`.
* **Parts IV to IX, uses of the rule** (`Applications`). Formulas for design and the least sanction in
  the game (`Design`), a relay of messages with a limited number of copies (`Relay`) and what any such
  relay can promise (`Timetable`), rules for the programs in `system/` (`System`), moves made at the
  same time (`Parallel`), transfers that lose something on the way (`Commons`), and who pays for a
  floor (`Reserve`).
* **Part X, the sandpile** (`Sandpile`, `SandpileRecurrence`, `SandpileReturn`, `SandpileGraph`). Every
  pile on a square grid settles, and in one way whatever the order; the piles that pass Dhar's burning
  test are the recurrent ones; one added grain never gives the same pile back.

**What is known.** Most of this is. Sharing whole units is studied as discrete load balancing (Ghosh
and Muthukrishnan 1996; Rabani, Sinclair and Wanka 1998) and as quantized consensus (Kashyap, Başar
and Srikant 2007). The sandpile is by Bak, Tang and Wiesenfeld (1987) and its burning test by Dhar
(1990). The game is textbook material. Each file names the sources we know of. We claim no new
mathematics, and our search was short.

**Who made this.** AI agents (Claude, made by Anthropic) wrote the proofs and the comments. No expert
has checked yet that the comments say what the theorems say.

**What the proofs rest on.** Every declaration depends at most on the axioms `propext` and
`Quot.sound`; the build checks this (`Tests.Audit`). No theorem is about the C code in `c/` or the
programs in `system/` and `commons/`; those are tested, or checked by other tools.
-/
