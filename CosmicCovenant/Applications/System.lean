import CosmicCovenant.Abstract.Profile
import CosmicCovenant.Applications.Relay

/-!
# Covenant System: the rules the kernel, messenger and witness must obey (Part VI)

The software in `system/` (kernel, messenger, witness) is ordinary code; these theorems are the
rules it is tested against on every verification run.

* **Kernel budgets.** Rebalancing keeps the total of the credits (`rebalance_conserves`), and an
  account at or above the floor stays there (`rebalance_floor`). If the schedule is complete and the
  total `S` is at least `n` times the floor, rebalancing ends with `⌊S/n⌋` or `⌊S/n⌋ + 1` credits on
  every account (`rebalance_fair`); so nobody starves if there is a credit for each account, `n ≤ S`
  (`rebalance_no_starvation`). With fewer credits than accounts some account has none.
* **Copy grants.** A grant of `t` copies from a holder of `x` to a holder of `y` leaves the giver
  one copy if it had one (`t ≤ x − 1`) and does not pass the midpoint (`2 t ≤ x − y`). The witness
  checks these two upper limits, among other conditions, on every grant it sees.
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

/-- **Kernel: the floor holds**: an account at or above the floor stays there, whatever the other
    accounts hold. -/
theorem rebalance_floor (floor : Nat) (pairs : List (ι × ι)) (credits : ι → Nat) {i : ι}
    (h : floor ≤ credits i) : floor ≤ sweep floor pairs credits i := by
  have := sweep_floor floor pairs credits i
  rwa [Nat.min_eq_left h] at this

/-- **Kernel: fair shares.** With a complete schedule and a total `S` of at least `n` times the
    floor, whatever each account starts with: after `⌊E/2⌋` passes or more, where
    `E = Σ credits² − ⌊S²/n⌋` at the start (`excessPotential`), every account holds `⌊S/n⌋` or
    `⌊S/n⌋ + 1` credits, and exactly `S mod n` accounts hold the larger amount. -/
theorem rebalance_fair {L : List ι} (hL : L.Nodup) (floor : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (hC : Complete L pairs) (credits : ι → Nat)
    (hT : L.length * floor ≤ sumOver L credits) {k : Nat}
    (hk : excessPotential L credits / 2 ≤ k) :
    (∀ i ∈ L, iter (sweep floor pairs) k credits i = sumOver L credits / L.length ∨
        iter (sweep floor pairs) k credits i = sumOver L credits / L.length + 1) ∧
      countVal L (iter (sweep floor pairs) k credits) (sumOver L credits / L.length + 1) =
        sumOver L credits % L.length :=
  sweep_reaches_profile hL floor pairs hS hC credits hT hk

/-- **Kernel: nobody starves**, if in addition there is a credit for each account: `n ≤ S`. -/
theorem rebalance_no_starvation {L : List ι} (hL : L.Nodup) (floor : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (hC : Complete L pairs) (credits : ι → Nat)
    (hT : L.length * floor ≤ sumOver L credits) (hn : L.length ≤ sumOver L credits) {k : Nat}
    (hk : excessPotential L credits / 2 ≤ k) :
    ∀ i ∈ L, 1 ≤ iter (sweep floor pairs) k credits i := by
  intro i hi
  have h1 : 1 ≤ sumOver L credits / L.length :=
    (Nat.le_div_iff_mul_le (length_pos_of_mem hi)).2 (by rw [Nat.one_mul]; exact hn)
  rcases (rebalance_fair hL floor pairs hS hC credits hT hk).1 i hi with h | h <;> omega

omit [DecidableEq ι] in
/-- **Grant rule, part 1**: a grant leaves the giver one copy, if it had one. -/
theorem grant_keeps_one (f : ι → Nat) (u v : ι) : shiftAmount 1 f u v ≤ f u - 1 :=
  shiftAmount_le_surplus 1 f u v

omit [DecidableEq ι] in
/-- **Grant rule, part 2**: a grant does not pass the midpoint between the two holders. -/
theorem grant_le_half_gap (f : ι → Nat) (u v : ι) : 2 * shiftAmount 1 f u v ≤ f u - f v :=
  two_shiftAmount_le_gap 1 f u v

/-- Example: 3 accounts holding (9, 0, 0) credits rebalance to (3, 3, 3). -/
theorem ex_rebalance :
    [0, 1, 2].map (iter (sweep 0 [((0 : Nat), 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]) 2
      (fun i => if i = 0 then 9 else 0)) = [3, 3, 3] := by decide

end CosmicCovenant.System
