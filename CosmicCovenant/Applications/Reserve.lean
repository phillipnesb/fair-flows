import CosmicCovenant.Abstract.Sums
import CosmicCovenant.Abstract.Sweep

/-!
# Reserve (Part IX): who pays for the floor

Every floor theorem in this library has the form "if everyone starts at or above `c`, everyone
stays at or above `c`". None says what happens when someone starts below. This file answers
that, and states the cost exactly.

* **Sharing alone cannot create a floor.** If the total is below `n · c`, someone is below `c`
  however the total is arranged (`floor_requires_total`, `short_total_leaves_someone_below`).
* **The shortfall is the exact price.** `shortfall L c f = Σ (c ∸ f i)`. Paying each account
  what it lacks (`topUp`) costs exactly the shortfall, puts everyone at the floor, and takes
  from no account (`topUp_ledger`, `topUp_floor`, `topUp_ge`).
* **Nothing cheaper works.** Any arrangement that takes from no account and puts everyone at the
  floor adds at least the shortfall (`shortfall_least`); with less, someone stays below
  (`short_reserve_leaves_someone_below`).
* **The reserve discharges the standing hypothesis.** After `topUp`, every sweep keeps the floor
  (`topUp_then_sweep_floor`), so the rest of the library applies.

The floor is therefore a promise kept by a named payer (the reserve), not a consequence of the
sharing rule. How the reserve is filled is outside this file.
-/

namespace CosmicCovenant.Reserve

open CosmicCovenant CosmicCovenant.Abstract

universe u

variable {ι : Type u}

/-- If one sum is smaller than another, some term is smaller (constructive). -/
theorem exists_lt_of_sumOver_lt (g h : ι → Nat) :
    ∀ L : List ι, sumOver L g < sumOver L h → ∃ i, i ∈ L ∧ g i < h i
  | [], hlt => absurd hlt (Nat.lt_irrefl 0)
  | x :: rest, hlt => by
      rw [sumOver_cons, sumOver_cons] at hlt
      by_cases hx : g x < h x
      · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hx⟩
      · have hrest : sumOver rest g < sumOver rest h := by omega
        obtain ⟨i, hi, hgi⟩ := exists_lt_of_sumOver_lt g h rest hrest
        exact ⟨i, List.mem_cons.mpr (Or.inr hi), hgi⟩

/-- **A floor needs enough in total**: if everyone listed has at least `c`, the total is at
    least `n · c`. -/
theorem floor_requires_total (L : List ι) (c : Nat) (f : ι → Nat) (h : ∀ i ∈ L, c ≤ f i) :
    L.length * c ≤ sumOver L f := by
  rw [← sumOver_const L c]
  exact sumOver_le L h

/-- **Sharing alone cannot create a floor**: with total below `n · c`, someone is below `c`. -/
theorem short_total_leaves_someone_below (L : List ι) (c : Nat) (f : ι → Nat)
    (h : sumOver L f < L.length * c) : ∃ i, i ∈ L ∧ f i < c := by
  rw [← sumOver_const L c] at h
  exact exists_lt_of_sumOver_lt f (fun _ => c) L h

/-- What the listed accounts lack, in total: `Σ (c ∸ f i)`. -/
def shortfall (L : List ι) (c : Nat) (f : ι → Nat) : Nat := sumOver L (fun i => c - f i)

/-- Pay each account exactly what it lacks. -/
def topUp (c : Nat) (f : ι → Nat) : ι → Nat := fun i => f i + (c - f i)

/-- After the top-up everyone is at or above the floor. -/
theorem topUp_floor (c : Nat) (f : ι → Nat) (i : ι) : c ≤ topUp c f i := by
  unfold topUp; omega

/-- The top-up takes from no one. -/
theorem topUp_ge (c : Nat) (f : ι → Nat) (i : ι) : f i ≤ topUp c f i := by
  unfold topUp; omega

/-- An account already at the floor receives nothing. -/
theorem topUp_of_le (c : Nat) (f : ι → Nat) {i : ι} (h : c ≤ f i) : topUp c f i = f i := by
  unfold topUp; omega

/-- **Exact cost**: `total after = total before + shortfall`. -/
theorem topUp_ledger (L : List ι) (c : Nat) (f : ι → Nat) :
    sumOver L (topUp c f) = sumOver L f + shortfall L c f :=
  sumOver_add L f (fun i => c - f i)

/-- If everyone is already at the floor, the shortfall is zero. -/
theorem shortfall_eq_zero (L : List ι) (c : Nat) (f : ι → Nat) (h : ∀ i ∈ L, c ≤ f i) :
    shortfall L c f = 0 := by
  unfold shortfall
  have hz : ∀ i ∈ L, c - f i = 0 := fun i hi => Nat.sub_eq_zero_of_le (h i hi)
  rw [sumOver_congr L (f := fun i => c - f i) (g := fun _ => 0) hz]
  exact sumOver_zero L

/-- **Reserve ledger**: a reserve `r` that covers the shortfall pays it and keeps the rest;
    accounts plus reserve are conserved. -/
theorem funded_conserves (L : List ι) (c : Nat) (f : ι → Nat) (r : Nat)
    (h : shortfall L c f ≤ r) :
    sumOver L (topUp c f) + (r - shortfall L c f) = sumOver L f + r := by
  rw [topUp_ledger]; omega

/-- **Nothing cheaper works**: any `g` that takes from no listed account and puts every listed
    account at the floor has added at least the shortfall. -/
theorem shortfall_least (L : List ι) (c : Nat) (f g : ι → Nat)
    (hfg : ∀ i ∈ L, f i ≤ g i) (hc : ∀ i ∈ L, c ≤ g i) :
    sumOver L f + shortfall L c f ≤ sumOver L g := by
  rw [← topUp_ledger]
  exact sumOver_le L (fun i hi => by
    have h1 := hfg i hi
    have h2 := hc i hi
    unfold topUp; omega)

/-- **A short reserve breaks the promise**: add less than the shortfall, taking from no one,
    and someone is still below the floor. -/
theorem short_reserve_leaves_someone_below (L : List ι) (c : Nat) (f g : ι → Nat) (r : Nat)
    (hfg : ∀ i ∈ L, f i ≤ g i) (hr : r < shortfall L c f)
    (hg : sumOver L g ≤ sumOver L f + r) : ∃ i, i ∈ L ∧ g i < c := by
  have hlt : sumOver L g < sumOver L (topUp c f) := by rw [topUp_ledger]; omega
  obtain ⟨i, hi, hgi⟩ := exists_lt_of_sumOver_lt g (topUp c f) L hlt
  refine ⟨i, hi, ?_⟩
  have h1 := hfg i hi
  unfold topUp at hgi; omega

/-- **The reserve discharges the standing hypothesis**: after the top-up, any sweep of guarded
    moves keeps everyone at the floor. -/
theorem topUp_then_sweep_floor [DecidableEq ι] (c : Nat) (pairs : List (ι × ι)) (f : ι → Nat)
    (i : ι) : c ≤ sweep c pairs (topUp c f) i :=
  sweep_lower_bound c pairs (topUp c f) (topUp_floor c f) i

/-- Example: floor 10, accounts `(40, 3, 12)`. The shortfall is 7; after the top-up the accounts
    are `(40, 10, 12)`; a reserve of 20 keeps 13. -/
theorem ex_reserve :
    shortfall [0, 1, 2] 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) = 7 ∧
    [0, 1, 2].map (topUp 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12))
      = [40, 10, 12] ∧
    20 - shortfall [0, 1, 2] 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12)
      = 13 := by
  decide

end CosmicCovenant.Reserve
