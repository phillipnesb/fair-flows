import CosmicCovenant.Abstract.Profile

/-!
# Distance from the mean

How far each amount lies from the mean `S / n`, stated without division; `S` is the total on `L`
and `n = |L|`. If the amounts are pairwise within `D`, then `|n · f i - S| ≤ (n - 1) · D`
(`near_mean_of_spread`). So on a complete schedule with floor `c`, if the total is at least `n · c`,
every account ends strictly within one unit of the mean (`sweep_within_one_of_mean`). Nobody need
hold the mean itself, which need not be a whole number.
-/

universe u

namespace CosmicCovenant.Abstract

section Mean

variable {ι : Type u}

/-- **Distance from the mean.** If the amounts of the `n` accounts of `L` are pairwise within `D`
    and `S` is their total, then `|n · f i - S| ≤ (n - 1) · D` for every account `i`. It is stated
    as `n · f i + D ≤ S + n · D` and `S + D ≤ n · f i + n · D`. -/
theorem near_mean_of_spread (f : ι → Nat) (L : List ι) (D : Nat)
    (hspread : ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + D) {i : ι} (hi : i ∈ L) :
    L.length * f i + D ≤ sumOver L f + L.length * D ∧
      sumOver L f + D ≤ L.length * f i + L.length * D := by
  constructor
  · have h : sumOver L (fun j => f i + (f j + D - f i)) = sumOver L (fun j => f j + D) :=
      sumOver_congr L (fun j hj => by
        have := hspread i hi j hj
        omega)
    rw [sumOver_add, sumOver_const, sumOver_add, sumOver_const] at h
    have hm : f i + D - f i ≤ sumOver L (fun j => f j + D - f i) :=
      le_sumOver_of_mem (fun j => f j + D - f i) hi
    omega
  · have h : sumOver L (fun j => f j + (f i + D - f j)) = sumOver L (fun _ => f i + D) :=
      sumOver_congr L (fun j hj => by
        have := hspread j hj i hi
        omega)
    rw [sumOver_add, sumOver_const, Nat.mul_add] at h
    have hm : f i + D - f i ≤ sumOver L (fun j => f i + D - f j) :=
      le_sumOver_of_mem (fun j => f i + D - f j) hi
    omega

variable [DecidableEq ι]

/-- On a complete schedule, from any start whose total `S` on the `n` accounts of `L` is at least
    `n · c`, after `E / 2` sweeps or more each account holds an amount `x` strictly within one unit
    of the mean: `|n · x - S| < n`. -/
theorem sweep_within_one_of_mean {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (hC : Complete L pairs) (f : ι → Nat)
    (hT : L.length * c ≤ sumOver L f) {k : Nat} (hk : excessPotential L f / 2 ≤ k) :
    ∀ i ∈ L, L.length * iter (sweep c pairs) k f i < sumOver L f + L.length ∧
      sumOver L f < L.length * iter (sweep c pairs) k f i + L.length := by
  intro i hi
  have h := near_mean_of_spread _ L 1 (sweep_reaches_close hL c pairs hS hC f hT hk) hi
  rw [iter_sweep_sumOver hL c pairs hS] at h
  exact ⟨by omega, by omega⟩

end Mean

end CosmicCovenant.Abstract
