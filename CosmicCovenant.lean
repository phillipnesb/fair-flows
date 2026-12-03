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
-- Part VI: rules for the kernel, messenger and witness in system/
import CosmicCovenant.Applications.System
-- Part VII: simultaneous moves on disjoint pairs
import CosmicCovenant.Applications.Parallel
-- Part VIII: lossy transfers and protected accounts
import CosmicCovenant.Applications.Commons
-- Part IX: who pays for the floor (shortfall, reserve)
import CosmicCovenant.Applications.Reserve
-- Part X: toppling on a grid (the Bak-Tang-Wiesenfeld sandpile)
import CosmicCovenant.Applications.Sandpile

/-!
# Cosmic Covenant Protocol (RFC-0001) — machine-checked formalization

Core Lean only (no Mathlib). Checked with Lean 4.14.0 and Lean 4.36.0.

**Part I — abstract core** (`CosmicCovenant.Algebra`, `CosmicCovenant.Abstract.*`). Every
substantive proof, phrased only in terms of mathematical objects: commutative monoids, sums
over duplicate-free lists, functions `ι → ℕ`, a quadratic potential, iteration, lower bounds,
residues modulo `2 ^ w`, positional digits, integers.

**Part II — interpretation layer** (`CosmicCovenant.Protocol.*`). The RFC-0001 vocabulary
(populations, mutual aid, dignity floor, sanctuary, shocks, machine words, byte codecs). Every
definition abbreviates a Part I object and every theorem is a short corollary.
`CosmicCovenant.Compat` keeps former names as deprecated aliases.

**Part III — human and machine arithmetic** (`CosmicCovenant.Representations.*`). The results
translated back into base 10 and base 2: positional numerals in any base (`Numerals`), the
column algorithms with carries, borrows and short division — pencil and paper in base 10,
ripple-carry circuits in base 2 (`Columns`), and `w`-bit register programs equal to the ℕ
formulas for every width, so no register overflows (`Machine`). `Examples` holds the worked
examples of the companion report (`report/build/main.pdf`), generated from `report/spec.py`.

**Part IV — design formulas** (`CosmicCovenant.Applications.Design`). Quantitative rules for
builders: the exact dissipation law and lifetime traffic bound, the minimal deterring sanction,
register sizing for exact totals, and single-change detection by the wrap-around checksum.

Trust base: every declaration depends at most on `propext` and `Quot.sound`
(checked at build time by `Tests.Audit`).
-/
