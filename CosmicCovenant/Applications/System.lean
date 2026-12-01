import CosmicCovenant.Abstract.Profile
import CosmicCovenant.Applications.Relay

/-!
# Covenant System: the rules the kernel, messenger and witness must obey (Part VI)

The software in `system/` (kernel, messenger, witness) is ordinary code; these theorems are the
rules it is tested against on every verification run.

* **Kernel budgets** — rebalancing credits between accounts conserves the total, never pushes
  an account below the floor, and with a complete schedule ends with every account holding
  `⌊S/n⌋` or `⌊S/n⌋ + 1` credits: nobody starves.
* **Copy grants** — a grant of `t` copies from a holder of `x` to a holder of `y` always keeps
  one copy (`t ≤ x − 1`) and never passes the midpoint (`2t ≤ x − y`). The witness checks
  exactly these two inequalities on every observed grant.
-/

namespace CosmicCovenant.System

open CosmicCovenant CosmicCovenant.Abstract

universe u

variable {ι : Type u} [DecidableEq ι]

/-- **Kernel: credits are conserved** by any rebalancing pass. -/
theorem rebalance_conserves {L : List ι} (hL : L.Nodup) (floor : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (credits : ι → Nat) :
    sumOver L (sweep floor pairs credits) = sumOver L credits :=
  sweep_sumOver hL floor pairs hS credits

/-- **Kernel: the floor holds**: no account at or above the floor is pushed below it. -/
theorem rebalance_floor (floor : Nat) (pairs : List (ι × ι)) (credits : ι → Nat)
    (h : ∀ i, floor ≤ credits i) (i : ι) : floor ≤ sweep floor pairs credits i :=
  sweep_lower_bound floor pairs credits h i

/-- **Kernel: nobody starves.** With a complete schedule, within `⌊E/2⌋` passes every account
    holds `⌊S/n⌋` or `⌊S/n⌋ + 1` credits. -/
theorem rebalance_fair {L : List ι} (hL : L.Nodup) (hne : L ≠ []) (pairs : List (ι × ι))
    (hS : Supported L pairs) (hC : Complete L pairs) (credits : ι → Nat) :
    ∃ k, k ≤ excessPotential L credits / 2 ∧ ∀ i ∈ L,
      sumOver L credits / L.length ≤ iter (sweep 0 pairs) k credits i := by
  obtain ⟨k, hk, hprof, _⟩ :=
    sweep_reaches_profile hL hne 0 pairs hS hC credits (fun _ => Nat.zero_le _)
  refine ⟨k, hk, fun i hi => ?_⟩
  rcases hprof i hi with h | h <;> omega

omit [DecidableEq ι] in
/-- **Grant rule, part 1**: a grant always leaves the holder one copy. -/
theorem grant_keeps_one (f : ι → Nat) (u v : ι) : shiftAmount 1 f u v ≤ f u - 1 :=
  shiftAmount_le_surplus 1 f u v

omit [DecidableEq ι] in
/-- **Grant rule, part 2**: a grant never passes the midpoint between the two holders. -/
theorem grant_le_half_gap (f : ι → Nat) (u v : ι) : 2 * shiftAmount 1 f u v ≤ f u - f v :=
  two_shiftAmount_le_gap 1 f u v

/-- Example: 3 accounts holding (9, 0, 0) credits rebalance to (3, 3, 3). -/
theorem ex_rebalance :
    [0, 1, 2].map (iter (sweep 0 [((0 : Nat), 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]) 2
      (fun i => if i = 0 then 9 else 0)) = [3, 3, 3] := by decide

end CosmicCovenant.System
