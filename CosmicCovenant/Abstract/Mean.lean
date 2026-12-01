import CosmicCovenant.Abstract.Profile
import CosmicCovenant.Abstract.Spread

/-!
# Distance from the exact mean

Division-free statements about how far each value lies from the mean `S / n`, where
`S = Σ f` and `n = |L|`:

* values pairwise within `D` satisfy `n · f i ≤ S + n · D` and `S ≤ n · f i + n · D`;
* values pairwise within one unit satisfy the strict bounds `n · f i < S + n` and
  `S < n · f i + n`, i.e. every value is the mean rounded down or up.

Combined with the convergence theorems: complete schedules end within one unit of the exact
mean, and schedules of walk-diameter `D` end within `D` of it.
-/

universe u

namespace CosmicCovenant.Abstract

section Mean

variable {ι : Type u}

theorem length_mul_le_sumOver_add (f : ι → Nat) (L : List ι) (D : Nat)
    (hspread : ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + D) {i : ι} (hi : i ∈ L) :
    L.length * f i ≤ sumOver L f + L.length * D := by
  have h := sumOver_le L (f := fun _ => f i) (g := fun j => f j + D)
    (fun j hj => hspread i hi j hj)
  rw [sumOver_const, sumOver_add, sumOver_const] at h
  exact h

theorem sumOver_le_length_mul_add (f : ι → Nat) (L : List ι) (D : Nat)
    (hspread : ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + D) {i : ι} (hi : i ∈ L) :
    sumOver L f ≤ L.length * f i + L.length * D := by
  have h := sumOver_le L (f := f) (g := fun _ => f i + D) (fun j hj => hspread j hj i hi)
  rw [sumOver_const, Nat.mul_add] at h
  exact h

/-- Values pairwise within one unit lie strictly within one unit of the mean (upper side). -/
theorem length_mul_lt_sumOver_add (f : ι → Nat) (L : List ι) (hne : L ≠ [])
    (hclose : ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + 1) {i : ι} (hi : i ∈ L) :
    L.length * f i < sumOver L f + L.length := by
  obtain ⟨hvals, hrem⟩ := profile_of_close f L hne hclose
  have hn := length_pos_of_ne_nil hne
  have hdm := Nat.div_add_mod (sumOver L f) L.length
  have hr := Nat.mod_lt (sumOver L f) hn
  have hle := le_sumOver_of_mem (fun j => f j - sumOver L f / L.length) hi
  simp only [hrem] at hle
  rcases hvals i hi with h | h
  · rw [h]
    omega
  · rw [h, Nat.mul_add, Nat.mul_one]
    rw [h] at hle
    omega

/-- Values pairwise within one unit lie strictly within one unit of the mean (lower side). -/
theorem sumOver_lt_length_mul_add (f : ι → Nat) (L : List ι) (hne : L ≠ [])
    (hclose : ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + 1) {i : ι} (hi : i ∈ L) :
    sumOver L f < L.length * f i + L.length := by
  obtain ⟨hvals, _⟩ := profile_of_close f L hne hclose
  have hn := length_pos_of_ne_nil hne
  have hdm := Nat.div_add_mod (sumOver L f) L.length
  have hr := Nat.mod_lt (sumOver L f) hn
  rcases hvals i hi with h | h
  · rw [h]
    omega
  · rw [h, Nat.mul_add, Nat.mul_one]
    omega

variable [DecidableEq ι]

/-- On a complete schedule, iterated sweeps end with every value within one unit of the exact
    mean: `|n · f i − S| < n`. -/
theorem sweep_reaches_mean {L : List ι} (hL : L.Nodup) (hne : L ≠ []) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (hC : Complete L pairs) (f : ι → Nat)
    (hf : ∀ i, c ≤ f i) :
    ∃ k, k ≤ excessPotential L f / 2 ∧ ∀ i ∈ L,
      L.length * iter (sweep c pairs) k f i < sumOver L f + L.length ∧
      sumOver L f < L.length * iter (sweep c pairs) k f i + L.length := by
  obtain ⟨k, hk, hfix⟩ := sweep_stabilises_excess hL c pairs hS f
  have hfk := iter_preserves (sweep c pairs) (fun g => ∀ i, c ≤ g i)
    (sweep_lower_bound c pairs) k f hf
  have hsumk : sumOver L (iter (sweep c pairs) k f) = sumOver L f :=
    iter_conserves (sweep c pairs) (sumOver L) (sweep_sumOver hL c pairs hS) k f
  have hclose := close_of_complete hC ((sweep_eq_self_iff_balanced hL c pairs hS _ hfk).1 hfix)
  refine ⟨k, hk, fun i hi => ⟨?_, ?_⟩⟩
  · rw [← hsumk]
    exact length_mul_lt_sumOver_add _ L hne hclose hi
  · rw [← hsumk]
    exact sumOver_lt_length_mul_add _ L hne hclose hi

end Mean

end CosmicCovenant.Abstract
