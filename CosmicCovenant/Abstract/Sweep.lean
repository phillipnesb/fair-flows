import CosmicCovenant.Abstract.Shift
import CosmicCovenant.Abstract.Iteration

/-!
# Sweeps: finite sequences of bounded shifts

`sweep c pairs f` applies `guardedShift c` along `pairs`, left to right. A sweep conserves
the total, keeps the lower bound, and either lowers the quadratic potential by at least `2`
or changes nothing. Hence repeated sweeps stabilise within half the potential, and within
half the excess potential. Fixed points are exactly the states with `f u ≤ f v + 1` on every
scheduled pair.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Sweep

variable {ι : Type u}

/-- Every index occurring in `pairs` lies in `L`. -/
def Supported (L : List ι) (pairs : List (ι × ι)) : Prop :=
  ∀ e ∈ pairs, e.1 ∈ L ∧ e.2 ∈ L

theorem supported_cons {L : List ι} {u v : ι} {rest : List (ι × ι)}
    (h : Supported L ((u, v) :: rest)) : (u ∈ L ∧ v ∈ L) ∧ Supported L rest :=
  ⟨h (u, v) (List.mem_cons.mpr (Or.inl rfl)),
    fun e he => h e (List.mem_cons.mpr (Or.inr he))⟩

variable [DecidableEq ι]

/-- Apply `guardedShift c` along a list of index pairs, left to right. -/
def sweep (c : Nat) : List (ι × ι) → (ι → Nat) → (ι → Nat)
  | [], f => f
  | (u, v) :: rest, f => sweep c rest (guardedShift c f u v)

theorem sweep_sumOver {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (pairs : List (ι × ι)), Supported L pairs → ∀ f, sumOver L (sweep c pairs f) = sumOver L f
  | [], _, _ => rfl
  | (u, v) :: rest, h, f => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons h
      show sumOver L (sweep c rest (guardedShift c f u v)) = sumOver L f
      exact (sweep_sumOver hL c rest hRest _).trans (sumOver_guardedShift hL c f hu hv)

theorem sweep_lower_bound (c : Nat) :
    ∀ (pairs : List (ι × ι)) (f : ι → Nat), (∀ i, c ≤ f i) → ∀ i, c ≤ sweep c pairs f i
  | [], _, hf => hf
  | (u, v) :: rest, f, hf =>
      sweep_lower_bound c rest (guardedShift c f u v) (guardedShift_lower_bound c f hf u v)

theorem sweep_sqSumOver_le {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (pairs : List (ι × ι)), Supported L pairs →
      ∀ f, sqSumOver L (sweep c pairs f) ≤ sqSumOver L f
  | [], _, _ => Nat.le_refl _
  | (u, v) :: rest, h, f => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons h
      show sqSumOver L (sweep c rest (guardedShift c f u v)) ≤ sqSumOver L f
      exact Nat.le_trans (sweep_sqSumOver_le hL c rest hRest _)
        (sqSumOver_guardedShift_le hL c f hu hv)

/-- A sweep either lowers the quadratic potential by at least `2` or changes nothing. -/
theorem sweep_drop_or_eq {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (pairs : List (ι × ι)), Supported L pairs →
      ∀ f, sqSumOver L (sweep c pairs f) + 2 ≤ sqSumOver L f ∨ sweep c pairs f = f
  | [], _, _ => Or.inr rfl
  | (u, v) :: rest, h, f => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons h
      show sqSumOver L (sweep c rest (guardedShift c f u v)) + 2 ≤ sqSumOver L f ∨
        sweep c rest (guardedShift c f u v) = f
      rcases guardedShift_drop_or_eq hL c f hu hv with hlt | heq
      · have hle := sweep_sqSumOver_le hL c rest hRest (guardedShift c f u v)
        exact Or.inl (by omega)
      · rw [heq]
        exact sweep_drop_or_eq hL c rest hRest f

theorem sweep_lt_or_eq {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) :
    sqSumOver L (sweep c pairs f) < sqSumOver L f ∨ sweep c pairs f = f := by
  rcases sweep_drop_or_eq hL c pairs hS f with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- A sweep either lowers the excess potential by at least `2` or changes nothing. -/
theorem sweep_excess_drop_or_eq {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) :
    excessPotential L (sweep c pairs f) + 2 ≤ excessPotential L f ∨ sweep c pairs f = f := by
  rcases sweep_drop_or_eq hL c pairs hS f with h | h
  · exact Or.inl (excessPotential_drop (sweep_sumOver hL c pairs hS f) h)
  · exact Or.inr h

/-- Repeated sweeps reach a fixed point within `Σ (f i)²` repetitions. -/
theorem sweep_stabilises {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (n : Nat) (f : ι → Nat) (hf : sqSumOver L f ≤ n) :
    ∃ k, k ≤ n ∧ sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f :=
  stabilises_within_potential (sweep c pairs) (sqSumOver L) (sweep_lt_or_eq hL c pairs hS) n f hf

/-- Repeated sweeps reach a fixed point within `Σ (f i)² / 2` repetitions. -/
theorem sweep_stabilises_half {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) :
    ∃ k, k ≤ sqSumOver L f / 2 ∧
      sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f :=
  stabilises_within_half (sweep c pairs) (sqSumOver L) (sweep_drop_or_eq hL c pairs hS) f

/-- Repeated sweeps reach a fixed point within `(Σf² − (Σf)²/|L|) / 2` repetitions. -/
theorem sweep_stabilises_excess {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) :
    ∃ k, k ≤ excessPotential L f / 2 ∧
      sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f :=
  stabilises_within_half (sweep c pairs) (excessPotential L)
    (sweep_excess_drop_or_eq hL c pairs hS) f

/-- A sweep fixes `f` exactly when every scheduled pair has zero shift amount at `f`. -/
theorem sweep_eq_self_iff {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (pairs : List (ι × ι)), Supported L pairs → ∀ f,
      sweep c pairs f = f ↔ ∀ e ∈ pairs, shiftAmount c f e.1 e.2 = 0
  | [], _, _ => ⟨fun _ _ he => (nomatch he), fun _ => rfl⟩
  | (u, v) :: rest, hS, f => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons hS
      show sweep c rest (guardedShift c f u v) = f ↔ _
      constructor
      · intro h
        have hg : guardedShift c f u v = f := by
          rcases sqSumOver_guardedShift_lt_or_eq hL c f hu hv with hlt | heq
          · have h1 := sweep_sqSumOver_le hL c rest hRest (guardedShift c f u v)
            rw [h] at h1
            exact absurd (Nat.lt_of_le_of_lt h1 hlt) (Nat.lt_irrefl _)
          · exact heq
        rw [hg] at h
        have hAll := (sweep_eq_self_iff hL c rest hRest f).1 h
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact (guardedShift_eq_self_iff c f u v).1 hg
        · exact hAll e he'
      · intro hAll
        have hg : guardedShift c f u v = f :=
          (guardedShift_eq_self_iff c f u v).2 (hAll (u, v) (List.mem_cons.mpr (Or.inl rfl)))
        rw [hg]
        exact (sweep_eq_self_iff hL c rest hRest f).2
          (fun e he => hAll e (List.mem_cons.mpr (Or.inr he)))

/-- Under the lower bound, a sweep fixes `f` exactly when every scheduled pair `(u, v)`
    satisfies `f u ≤ f v + 1`. -/
theorem sweep_eq_self_iff_balanced {L : List ι} (hL : L.Nodup) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (f : ι → Nat) (hf : ∀ i, c ≤ f i) :
    sweep c pairs f = f ↔ ∀ e ∈ pairs, f e.1 ≤ f e.2 + 1 := by
  rw [sweep_eq_self_iff hL c pairs hS f]
  constructor
  · intro h e he
    exact (shiftAmount_eq_zero_iff c f e.1 e.2 (hf e.2)).1 (h e he)
  · intro h e he
    exact (shiftAmount_eq_zero_iff c f e.1 e.2 (hf e.2)).2 (h e he)

-- With no assumption on the state, a sweep fixes `f` exactly when every scheduled pair `(u, v)`
-- has `u` at or below the lower bound, or `f u ≤ f v + 1`.
theorem sweep_eq_self_iff_stuck_or_close {L : List ι} (hL : L.Nodup) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (f : ι → Nat) :
    sweep c pairs f = f ↔ ∀ e ∈ pairs, f e.1 ≤ c ∨ f e.1 ≤ f e.2 + 1 := by
  rw [sweep_eq_self_iff hL c pairs hS f]
  constructor
  · intro h e he
    exact (shiftAmount_eq_zero_iff_stuck_or_close c f e.1 e.2).1 (h e he)
  · intro h e he
    exact (shiftAmount_eq_zero_iff_stuck_or_close c f e.1 e.2).2 (h e he)

/-- Iterated sweeps reach a balanced state within `Σ (f i)² / 2` repetitions. -/
theorem sweep_reaches_balanced {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) (hf : ∀ i, c ≤ f i) :
    ∃ k, k ≤ sqSumOver L f / 2 ∧
      ∀ e ∈ pairs, iter (sweep c pairs) k f e.1 ≤ iter (sweep c pairs) k f e.2 + 1 := by
  obtain ⟨k, hk, hfix⟩ := sweep_stabilises_half hL c pairs hS f
  have hfk := iter_preserves (sweep c pairs) (fun g => ∀ i, c ≤ g i)
    (sweep_lower_bound c pairs) k f hf
  exact ⟨k, hk, (sweep_eq_self_iff_balanced hL c pairs hS _ hfk).1 hfix⟩

end Sweep

end CosmicCovenant.Abstract
