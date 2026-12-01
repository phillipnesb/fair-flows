import CosmicCovenant.Abstract.Sweep

/-!
# Arbitrary step sequences and fairness

A step sequence `s : ℕ → ι × ι` chooses, at each time, which pair to apply a bounded shift
to — in any order, possibly adversarially. `run c s f t` is the state after `t` steps and
`productiveCount c s f t` counts the steps before `t` that moved a positive amount.

* **Bounded work in any order.** `excessPotential (run t) + 2 · productiveCount t ≤
  excessPotential f`, so at most `excessPotential f / 2` steps ever change anything.
* **Fairness.** If every pair of a list `pairs` occurs in every window of `W` consecutive
  steps, then by time `(excessPotential f / 2) · W` the state is balanced on `pairs`
  (`f u ≤ f v + 1`), and if the sequence uses only `pairs` it never changes again.
-/

universe u

namespace CosmicCovenant.Abstract

section Runs

variable {ι : Type u} [DecidableEq ι]

/-- State after `t` steps of the step sequence `s`. -/
def run (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → (ι → Nat)
  | 0 => f
  | t + 1 => guardedShift c (run c s f t) (s t).1 (s t).2

/-- Number of steps before time `t` that moved a positive amount. -/
def productiveCount (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => productiveCount c s f t +
      (if 0 < shiftAmount c (run c s f t) (s t).1 (s t).2 then 1 else 0)

/-- The step sequence only uses indices in `L`. -/
def RunSupported (L : List ι) (s : Nat → ι × ι) : Prop :=
  ∀ t, (s t).1 ∈ L ∧ (s t).2 ∈ L

theorem run_sumOver {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) : ∀ t, sumOver L (run c s f t) = sumOver L f
  | 0 => rfl
  | t + 1 => by
      show sumOver L (guardedShift c (run c s f t) (s t).1 (s t).2) = sumOver L f
      rw [sumOver_guardedShift hL c _ (hs t).1 (hs t).2]
      exact run_sumOver hL c s hs f t

theorem run_lower_bound (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (hf : ∀ i, c ≤ f i) :
    ∀ t, ∀ i, c ≤ run c s f t i
  | 0 => hf
  | t + 1 => guardedShift_lower_bound c _ (run_lower_bound c s f hf t) _ _

theorem run_succ_of_unproductive (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat)
    (h : shiftAmount c (run c s f t) (s t).1 (s t).2 = 0) :
    run c s f (t + 1) = run c s f t :=
  (guardedShift_eq_self_iff c _ _ _).2 h

/-- **Bounded work.** Each productive step lowers the excess potential by at least `2`. -/
theorem excessPotential_run_add {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) :
    ∀ t, excessPotential L (run c s f t) + 2 * productiveCount c s f t ≤ excessPotential L f
  | 0 => Nat.le_refl _
  | t + 1 => by
      have ih := excessPotential_run_add hL c s hs f t
      show excessPotential L (guardedShift c (run c s f t) (s t).1 (s t).2) +
          2 * (productiveCount c s f t +
            (if 0 < shiftAmount c (run c s f t) (s t).1 (s t).2 then 1 else 0)) ≤ _
      by_cases hPos : 0 < shiftAmount c (run c s f t) (s t).1 (s t).2
      · have hd := excessPotential_guardedShift_drop hL c (run c s f t) (hs t).1 (hs t).2 hPos
        rw [if_pos' hPos]
        omega
      · have hId : guardedShift c (run c s f t) (s t).1 (s t).2 = run c s f t :=
          (guardedShift_eq_self_iff c _ _ _).2 (by omega)
        rw [if_neg' hPos, hId]
        omega

/-- **Any order, bounded work.** However the steps are chosen, at most
    `excessPotential L f / 2` of them ever move a positive amount. -/
theorem productiveCount_le {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (t : Nat) :
    productiveCount c s f t ≤ excessPotential L f / 2 := by
  have h := excessPotential_run_add hL c s hs f t
  omega

theorem productiveCount_mono (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    ∀ i, productiveCount c s f t ≤ productiveCount c s f (t + i)
  | 0 => Nat.le_refl _
  | i + 1 => by
      have ih := productiveCount_mono c s f t i
      show productiveCount c s f t ≤ productiveCount c s f (t + i) +
        (if 0 < shiftAmount c (run c s f (t + i)) (s (t + i)).1 (s (t + i)).2 then 1 else 0)
      omega

/-- In a window where the count does not grow, no step moves anything. -/
theorem unproductive_of_stall (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (a m : Nat)
    (hstall : productiveCount c s f (a + m) = productiveCount c s f a) {i : Nat} (hi : i < m) :
    shiftAmount c (run c s f (a + i)) (s (a + i)).1 (s (a + i)).2 = 0 := by
  have h1 := productiveCount_mono c s f a i
  have h2 := productiveCount_mono c s f (a + i + 1) (m - i - 1)
  have he : a + i + 1 + (m - i - 1) = a + m := by omega
  rw [he] at h2
  have hstep : productiveCount c s f (a + i + 1) = productiveCount c s f (a + i) +
      (if 0 < shiftAmount c (run c s f (a + i)) (s (a + i)).1 (s (a + i)).2 then 1 else 0) := rfl
  by_cases hPos : 0 < shiftAmount c (run c s f (a + i)) (s (a + i)).1 (s (a + i)).2
  · rw [if_pos' hPos] at hstep
    omega
  · omega

/-- In a window where the count does not grow, the state does not change. -/
theorem run_const_of_stall (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (a m : Nat)
    (hstall : productiveCount c s f (a + m) = productiveCount c s f a) :
    ∀ i, i ≤ m → run c s f (a + i) = run c s f a
  | 0, _ => rfl
  | i + 1, hi => by
      show run c s f (a + i + 1) = run c s f a
      rw [run_succ_of_unproductive c s f (a + i)
        (unproductive_of_stall c s f a m hstall (by omega))]
      exact run_const_of_stall c s f a m hstall i (by omega)

/-- **Fairness.** If every pair in `pairs` occurs in every window of `W` consecutive steps,
    then some time `T ≤ (excessPotential L f / 2) · W` has a state balanced on `pairs`. -/
theorem fair_run_reaches_balanced {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (hf : ∀ i, c ≤ f i) (pairs : List (ι × ι)) (W : Nat)
    (hfair : ∀ t, ∀ e ∈ pairs, ∃ i, i < W ∧ s (t + i) = e) :
    ∃ T, T ≤ excessPotential L f / 2 * W ∧
      ∀ e ∈ pairs, run c s f T e.1 ≤ run c s f T e.2 + 1 := by
  have hmono : ∀ j, productiveCount c s f (j * W) ≤ productiveCount c s f ((j + 1) * W) := by
    intro j
    rw [Nat.succ_mul]
    exact productiveCount_mono c s f (j * W) W
  have hbound : productiveCount c s f ((excessPotential L f / 2 + 1) * W) <
      productiveCount c s f (0 * W) + (excessPotential L f / 2 + 1) := by
    have := productiveCount_le hL c s hs f ((excessPotential L f / 2 + 1) * W)
    rw [Nat.zero_mul]
    show _ < 0 + _
    omega
  obtain ⟨j, hj, hstall⟩ :=
    exists_stall (fun j => productiveCount c s f (j * W)) hmono _ hbound
  have hstall' : productiveCount c s f (j * W + W) = productiveCount c s f (j * W) := by
    rw [← Nat.succ_mul]
    exact hstall
  refine ⟨j * W, Nat.mul_le_mul_right W (Nat.le_of_lt_succ hj), fun e he => ?_⟩
  obtain ⟨i, hi, hsi⟩ := hfair (j * W) e he
  have h0 := unproductive_of_stall c s f (j * W) W hstall' hi
  rw [run_const_of_stall c s f (j * W) W hstall' i (Nat.le_of_lt hi), hsi] at h0
  exact (shiftAmount_eq_zero_iff c _ e.1 e.2 (run_lower_bound c s f hf _ e.2)).1 h0

/-- **Absorption.** Once the state is balanced on `pairs`, a step sequence that only uses
    pairs from `pairs` never changes it again. -/
theorem run_stays_of_balanced (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (hf : ∀ i, c ≤ f i)
    (pairs : List (ι × ι)) (hsp : ∀ t, s t ∈ pairs) (T : Nat)
    (hbal : ∀ e ∈ pairs, run c s f T e.1 ≤ run c s f T e.2 + 1) :
    ∀ i, run c s f (T + i) = run c s f T
  | 0 => rfl
  | i + 1 => by
      have ih := run_stays_of_balanced c s f hf pairs hsp T hbal i
      show run c s f (T + i + 1) = run c s f T
      rw [run_succ_of_unproductive c s f (T + i), ih]
      rw [ih, shiftAmount_eq_zero_iff c _ _ _ (run_lower_bound c s f hf T _)]
      exact hbal _ (hsp (T + i))

end Runs

end CosmicCovenant.Abstract
