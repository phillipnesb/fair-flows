import CosmicCovenant.Abstract.Shift
import CosmicCovenant.Abstract.Iteration

/-!
# Sweeps: finite sequences of guarded moves

`sweep c pairs f` applies `guardedShift c` along `pairs`, left to right. From any state:

* a sweep conserves the total (`sweep_sumOver`) and keeps the floor account by account
  (`sweep_floor`);
* it lowers the quadratic potential by at least `2` or changes nothing (`sweep_drop_or_eq`);
* it changes nothing, and the state is called *settled*, exactly when every scheduled pair `(u, v)`
  has `f u ≤ c` or `f u ≤ f v + 1` (`sweep_eq_self_iff_stuck_or_close`); if every receiver is at or
  above `c`, exactly when `f u ≤ f v + 1` on every pair (`sweep_eq_self_iff_balanced`);
* repeated sweeps settle: with starting excess `E`, every sweep after the first `E / 2` changes
  nothing (`sweep_settled_from`). Here and below `/` is division rounded down. `LogClock` has a
  second bound, linear in the number of bits of the amounts.

If every account starts at or above `c`, the floor never comes into play and the rule moves what
it would move with floor `0` (`sweep_floor_idle`).

Exchanges of whole units like these are well studied, as discrete load balancing (Ghosh and
Muthukrishnan 1996; Rabani, Sinclair and Wanka 1998) and as quantized consensus (Kashyap, Başar
and Srikant 2007). Nothing in this file is claimed as new.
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

-- Every finite schedule is supported on some duplicate-free list.
theorem exists_support : ∀ pairs : List (ι × ι), ∃ L : List ι, L.Nodup ∧ Supported L pairs
  | [] => ⟨[], List.nodup_nil, fun _ he => nomatch he⟩
  | (u, v) :: rest => by
      have add : ∀ (x : ι) (L : List ι), L.Nodup →
          ∃ L' : List ι, L'.Nodup ∧ x ∈ L' ∧ ∀ i ∈ L, i ∈ L' := by
        intro x L hL
        by_cases hx : x ∈ L
        · exact ⟨L, hL, hx, fun _ hi => hi⟩
        · exact ⟨x :: L, List.nodup_cons.mpr ⟨hx, hL⟩, List.mem_cons.mpr (Or.inl rfl),
            fun _ hi => List.mem_cons.mpr (Or.inr hi)⟩
      obtain ⟨L, hL, hS⟩ := exists_support rest
      obtain ⟨L1, hL1, hv, h1⟩ := add v L hL
      obtain ⟨L2, hL2, hu, h2⟩ := add u L1 hL1
      refine ⟨L2, hL2, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hu, h2 _ hv⟩
      · exact ⟨h2 _ (h1 _ (hS e he').1), h2 _ (h1 _ (hS e he').2)⟩

/-- Apply `guardedShift c` along a list of index pairs, left to right. -/
def sweep (c : Nat) : List (ι × ι) → (ι → Nat) → (ι → Nat)
  | [], f => f
  | (u, v) :: rest, f => sweep c rest (guardedShift c f u v)

/-- **A sweep conserves the total**, from any state. -/
theorem sweep_sumOver {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (pairs : List (ι × ι)), Supported L pairs → ∀ f, sumOver L (sweep c pairs f) = sumOver L f
  | [], _, _ => rfl
  | (u, v) :: rest, h, f => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons h
      show sumOver L (sweep c rest (guardedShift c f u v)) = sumOver L f
      exact (sweep_sumOver hL c rest hRest _).trans (sumOver_guardedShift hL c f hu hv)

/-- **The floor is kept account by account.** After a sweep, account `k` holds at least
    `min c (f k)`: whoever is at or above `c` stays there, whoever else is below it, and whoever is
    below `c` never loses. -/
theorem sweep_floor (c : Nat) :
    ∀ (pairs : List (ι × ι)) (f : ι → Nat) (k : ι), min c (f k) ≤ sweep c pairs f k
  | [], _, _ => Nat.min_le_right _ _
  | (u, v) :: rest, f, k => by
      have h1 := guardedShift_floor c f u v k
      have h2 := sweep_floor c rest (guardedShift c f u v) k
      show min c (f k) ≤ sweep c rest (guardedShift c f u v) k
      omega

theorem sweep_lower_bound (c : Nat) (pairs : List (ι × ι)) (f : ι → Nat) (hf : ∀ i, c ≤ f i) :
    ∀ i, c ≤ sweep c pairs f i := by
  intro i
  have h1 := sweep_floor c pairs f i
  have h2 := hf i
  omega

/-- **When everyone starts at or above the floor, the floor never comes into play.** If every
    account of `L` holds at least `c`, the sweep with floor `c` is the sweep with floor `0`. (A
    giver hands over at most half the gap, so it stays at or above a receiver who is already at the
    floor.) -/
theorem sweep_floor_idle {L : List ι} (c : Nat) :
    ∀ (pairs : List (ι × ι)), Supported L pairs → ∀ f : ι → Nat, (∀ i ∈ L, c ≤ f i) →
      sweep c pairs f = sweep 0 pairs f
  | [], _, _, _ => rfl
  | (u, v) :: rest, hS, f, hf => by
      obtain ⟨⟨_, hv⟩, hRest⟩ := supported_cons hS
      have hg : guardedShift c f u v = guardedShift 0 f u v := by
        unfold guardedShift
        rw [shiftAmount_eq_halfGap c f u v (hf v hv),
          shiftAmount_eq_halfGap 0 f u v (Nat.zero_le _)]
      show sweep c rest (guardedShift c f u v) = sweep 0 rest (guardedShift 0 f u v)
      rw [← hg]
      exact sweep_floor_idle c rest hRest _ (fun i hi => by
        have h1 := guardedShift_floor c f u v i
        have h2 := hf i hi
        omega)

theorem sweep_sqSumOver_le {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (pairs : List (ι × ι)), Supported L pairs →
      ∀ f, sqSumOver L (sweep c pairs f) ≤ sqSumOver L f
  | [], _, _ => Nat.le_refl _
  | (u, v) :: rest, h, f => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons h
      show sqSumOver L (sweep c rest (guardedShift c f u v)) ≤ sqSumOver L f
      exact Nat.le_trans (sweep_sqSumOver_le hL c rest hRest _)
        (sqSumOver_guardedShift_le hL c f hu hv)

/-- A sweep lowers the quadratic potential by at least `2` or changes nothing, from any state. -/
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

theorem sweep_excess_drop_or_eq {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) :
    excessPotential L (sweep c pairs f) + 2 ≤ excessPotential L f ∨ sweep c pairs f = f := by
  have he := excessPotential_add_sqSumOver (sweep_sumOver hL c pairs hS f)
  rcases sweep_drop_or_eq hL c pairs hS f with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

end Sweep

/-! ## Which states a sweep leaves alone -/

section Fixed

variable {ι : Type u} [DecidableEq ι]

theorem sweep_eq_self_iff (c : Nat) : ∀ (pairs : List (ι × ι)) (f : ι → Nat),
    sweep c pairs f = f ↔ ∀ e ∈ pairs, shiftAmount c f e.1 e.2 = 0
  | [], _ => ⟨fun _ _ he => (nomatch he), fun _ => rfl⟩
  | (u, v) :: rest, f => by
      show sweep c rest (guardedShift c f u v) = f ↔ _
      constructor
      · intro h
        have hg : guardedShift c f u v = f := by
          obtain ⟨L, hL, hS⟩ := exists_support ((u, v) :: rest)
          obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons hS
          rcases guardedShift_drop_or_eq hL c f hu hv with hlt | heq
          · have h1 := sweep_sqSumOver_le hL c rest hRest (guardedShift c f u v)
            rw [h] at h1
            exfalso
            omega
          · exact heq
        rw [hg] at h
        have hAll := (sweep_eq_self_iff c rest f).1 h
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact (guardedShift_eq_self_iff c f u v).1 hg
        · exact hAll e he'
      · intro hAll
        have hg : guardedShift c f u v = f :=
          (guardedShift_eq_self_iff c f u v).2 (hAll (u, v) (List.mem_cons.mpr (Or.inl rfl)))
        rw [hg]
        exact (sweep_eq_self_iff c rest f).2
          (fun e he => hAll e (List.mem_cons.mpr (Or.inr he)))

/-- **The fixed states.** A sweep leaves `f` unchanged exactly when every scheduled pair `(u, v)`
    has `f u ≤ c` (the giver has nothing above the floor) or `f u ≤ f v + 1`. Nothing is assumed
    about the state. -/
theorem sweep_eq_self_iff_stuck_or_close (c : Nat) (pairs : List (ι × ι)) (f : ι → Nat) :
    sweep c pairs f = f ↔ ∀ e ∈ pairs, f e.1 ≤ c ∨ f e.1 ≤ f e.2 + 1 := by
  rw [sweep_eq_self_iff c pairs f]
  constructor
  · intro h e he
    exact (shiftAmount_eq_zero_iff_stuck_or_close c f e.1 e.2).1 (h e he)
  · intro h e he
    exact (shiftAmount_eq_zero_iff_stuck_or_close c f e.1 e.2).2 (h e he)

/-- **The fixed states when every receiver is at or above the floor**: exactly those with
    `f u ≤ f v + 1` on every scheduled pair `(u, v)`. The receiver may hold any amount more than the
    giver. -/
theorem sweep_eq_self_iff_balanced (c : Nat) (pairs : List (ι × ι)) (f : ι → Nat)
    (hf : ∀ e ∈ pairs, c ≤ f e.2) :
    sweep c pairs f = f ↔ ∀ e ∈ pairs, f e.1 ≤ f e.2 + 1 := by
  rw [sweep_eq_self_iff c pairs f]
  constructor
  · intro h e he
    exact (shiftAmount_eq_zero_iff c f e.1 e.2 (hf e he)).1 (h e he)
  · intro h e he
    exact (shiftAmount_eq_zero_iff c f e.1 e.2 (hf e he)).2 (h e he)

end Fixed

/-! ## Repeated sweeps -/

section Repeated

variable {ι : Type u} [DecidableEq ι]

theorem iter_sweep_sumOver {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (k : Nat) (f : ι → Nat) :
    sumOver L (iter (sweep c pairs) k f) = sumOver L f :=
  iter_conserves (sweep c pairs) (sumOver L) (sweep_sumOver hL c pairs hS) k f

theorem iter_sweep_floor (c : Nat) (pairs : List (ι × ι)) (k : Nat) (f : ι → Nat) (i : ι) :
    min c (f i) ≤ iter (sweep c pairs) k f i :=
  iter_preserves (sweep c pairs) (fun g => min c (f i) ≤ g i)
    (fun g hg => by
      have h := sweep_floor c pairs g i
      omega) k f (Nat.min_le_right _ _)

/-- **Sweeps settle, and stay settled.** With starting excess `E`, every sweep after the first
    `E / 2` changes nothing. The start is arbitrary. What the settled state looks like is said by
    `sweep_eq_self_iff_stuck_or_close`. -/
theorem sweep_settled_from {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) {k : Nat} (hk : excessPotential L f / 2 ≤ k) :
    sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f :=
  stabilises_within_half (sweep c pairs) (excessPotential L)
    (sweep_excess_drop_or_eq hL c pairs hS) f hk

theorem sweep_stabilises_excess {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) :
    ∃ k, k ≤ excessPotential L f / 2 ∧
      sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f :=
  ⟨_, Nat.le_refl _, sweep_settled_from hL c pairs hS f (Nat.le_refl _)⟩

/-- If every account of `L` starts at or above the floor, then after `E / 2` sweeps or more every
    scheduled pair `(u, v)` has `f u ≤ f v + 1`, where `E` is the starting excess. -/
theorem sweep_reaches_balanced {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) (hf : ∀ i ∈ L, c ≤ f i) {k : Nat}
    (hk : excessPotential L f / 2 ≤ k) :
    ∀ e ∈ pairs, iter (sweep c pairs) k f e.1 ≤ iter (sweep c pairs) k f e.2 + 1 :=
  (sweep_eq_self_iff_balanced c pairs _ (fun e he => by
    have h1 := iter_sweep_floor c pairs k f e.2
    have h2 := hf e.2 (hS e he).2
    omega)).1 (sweep_settled_from hL c pairs hS f hk)

end Repeated

end CosmicCovenant.Abstract
