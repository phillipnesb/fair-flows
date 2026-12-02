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

section Volume

/-!
## Volume against moves

`runVolume` is the total amount moved in the first `t` steps of a run and `runSqVolume` the
sum of the squares of those amounts. The potential pays for the squares, and Cauchy–Schwarz
turns that into a bound on the volume in terms of the number of productive steps:
`2 · V² ≤ m · E(f)`, in any order of steps.
-/

variable {ι : Type u} [DecidableEq ι]

/-- Total amount moved in the first `t` steps. -/
def runVolume (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => runVolume c s f t + shiftAmount c (run c s f t) (s t).1 (s t).2

/-- Sum of the squares of the amounts moved in the first `t` steps. -/
def runSqVolume (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => runSqVolume c s f t +
      shiftAmount c (run c s f t) (s t).1 (s t).2 * shiftAmount c (run c s f t) (s t).1 (s t).2

/-- A bounded shift of amount `d` lowers the quadratic potential by at least `2d²`. -/
theorem sqSumOver_guardedShift_add_sq {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (guardedShift c f u v) + 2 * (shiftAmount c f u v * shiftAmount c f u v) ≤
      sqSumOver L f := by
  by_cases huv : u = v
  · subst huv
    rw [guardedShift_self, shiftAmount_self]
    exact Nat.le_refl _
  · have hAdd := sqSumOver_shift_add hL f hu hv huv (shiftAmount c f u v)
    have hId := sq_shift_identity (f u) (f v) (shiftAmount c f u v)
      (two_shiftAmount_le_gap c f u v)
    have hassoc : 2 * shiftAmount c f u v * shiftAmount c f u v =
        2 * (shiftAmount c f u v * shiftAmount c f u v) := Nat.mul_assoc 2 _ _
    show sqSumOver L (shift f u v (shiftAmount c f u v)) + _ ≤ _
    omega

/-- **Energy pays for squared volume.** In any order, the potential still held plus twice
    the sum of squared amounts moved is at most the starting potential. -/
theorem sqSumOver_run_add_runSqVolume {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) :
    ∀ t, sqSumOver L (run c s f t) + 2 * runSqVolume c s f t ≤ sqSumOver L f
  | 0 => Nat.le_refl _
  | t + 1 => by
      have ih := sqSumOver_run_add_runSqVolume hL c s hs f t
      have hstep := sqSumOver_guardedShift_add_sq hL c (run c s f t) (hs t).1 (hs t).2
      show sqSumOver L (guardedShift c (run c s f t) (s t).1 (s t).2) +
          2 * (runSqVolume c s f t + shiftAmount c (run c s f t) (s t).1 (s t).2 *
            shiftAmount c (run c s f t) (s t).1 (s t).2) ≤ _
      omega

/-- The same bound for the excess potential. -/
theorem two_runSqVolume_le_excessPotential {L : List ι} (hL : L.Nodup) (c : Nat)
    (s : Nat → ι × ι) (hs : RunSupported L s) (f : ι → Nat) (t : Nat) :
    2 * runSqVolume c s f t ≤ excessPotential L f := by
  have h := sqSumOver_run_add_runSqVolume hL c s hs f t
  have hM := sq_sumOver_div_le (run c s f t) L
  rw [run_sumOver hL c s hs f t] at hM
  unfold excessPotential
  omega

/-- Weighted form: `2ab·V ≤ a²·m + b²·Q` for every pair of weights. -/
theorem runVolume_weighted (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (a b : Nat) :
    ∀ t, 2 * (a * b * runVolume c s f t) ≤
      a * a * productiveCount c s f t + b * b * runSqVolume c s f t
  | 0 => Nat.le_refl _
  | t + 1 => by
      have ih := runVolume_weighted c s f a b t
      show 2 * (a * b * (runVolume c s f t + shiftAmount c (run c s f t) (s t).1 (s t).2)) ≤
        a * a * (productiveCount c s f t +
          (if 0 < shiftAmount c (run c s f t) (s t).1 (s t).2 then 1 else 0)) +
        b * b * (runSqVolume c s f t + shiftAmount c (run c s f t) (s t).1 (s t).2 *
          shiftAmount c (run c s f t) (s t).1 (s t).2)
      by_cases hPos : 0 < shiftAmount c (run c s f t) (s t).1 (s t).2
      · rw [if_pos' hPos]
        have h2 := two_mul_le_sq_add_sq a (b * shiftAmount c (run c s f t) (s t).1 (s t).2)
        have e1 : b * shiftAmount c (run c s f t) (s t).1 (s t).2 *
            (b * shiftAmount c (run c s f t) (s t).1 (s t).2) =
            b * b * (shiftAmount c (run c s f t) (s t).1 (s t).2 *
              shiftAmount c (run c s f t) (s t).1 (s t).2) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm _ b]
        have e2 : a * (b * shiftAmount c (run c s f t) (s t).1 (s t).2) =
            a * b * shiftAmount c (run c s f t) (s t).1 (s t).2 := (Nat.mul_assoc _ _ _).symm
        rw [e1, e2] at h2
        simp only [Nat.mul_add, Nat.mul_one]
        omega
      · have h0 : shiftAmount c (run c s f t) (s t).1 (s t).2 = 0 := by omega
        rw [if_neg' hPos, h0]
        simpa only [Nat.add_zero, Nat.mul_zero] using ih

/-- No productive step, no volume. -/
theorem runVolume_eq_zero_of_productiveCount_eq_zero (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) :
    ∀ t, productiveCount c s f t = 0 → runVolume c s f t = 0
  | 0, _ => rfl
  | t + 1, h => by
      have hstep : productiveCount c s f (t + 1) = productiveCount c s f t +
        (if 0 < shiftAmount c (run c s f t) (s t).1 (s t).2 then 1 else 0) := rfl
      by_cases hPos : 0 < shiftAmount c (run c s f t) (s t).1 (s t).2
      · rw [if_pos' hPos] at hstep
        omega
      · rw [if_neg' hPos] at hstep
        have ih := runVolume_eq_zero_of_productiveCount_eq_zero c s f t (by omega)
        show runVolume c s f t + shiftAmount c (run c s f t) (s t).1 (s t).2 = 0
        omega

/-- **Cauchy–Schwarz for a run.** `V² ≤ m · Q`. -/
theorem runVolume_sq_le (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    runVolume c s f t * runVolume c s f t ≤ productiveCount c s f t * runSqVolume c s f t := by
  rcases Nat.eq_zero_or_pos (productiveCount c s f t) with hm | hm
  · rw [runVolume_eq_zero_of_productiveCount_eq_zero c s f t hm, hm]
    exact Nat.le_of_eq (by simp only [Nat.mul_zero, Nat.zero_mul])
  · have h := runVolume_weighted c s f (runVolume c s f t) (productiveCount c s f t) t
    -- 2·V·m·V ≤ V·V·m + m·m·Q, so m·(V·V) ≤ m·(m·Q)
    have e1 : runVolume c s f t * productiveCount c s f t * runVolume c s f t =
        productiveCount c s f t * (runVolume c s f t * runVolume c s f t) := by
      rw [Nat.mul_comm (runVolume c s f t) (productiveCount c s f t), Nat.mul_assoc]
    have e2 : runVolume c s f t * runVolume c s f t * productiveCount c s f t =
        productiveCount c s f t * (runVolume c s f t * runVolume c s f t) := Nat.mul_comm _ _
    have e3 : productiveCount c s f t * productiveCount c s f t * runSqVolume c s f t =
        productiveCount c s f t * (productiveCount c s f t * runSqVolume c s f t) :=
      Nat.mul_assoc _ _ _
    rw [e1, e2, e3] at h
    exact Nat.le_of_mul_le_mul_left (by omega) hm

/-- **Volume against moves.** In any order of steps, twice the square of the total amount
    moved is at most the number of productive steps times the starting excess potential. -/
theorem two_runVolume_sq_le {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (t : Nat) :
    2 * (runVolume c s f t * runVolume c s f t) ≤
      productiveCount c s f t * excessPotential L f := by
  have h1 := runVolume_sq_le c s f t
  have h2 := two_runSqVolume_le_excessPotential hL c s hs f t
  have h3 := Nat.mul_le_mul_left (productiveCount c s f t) h2
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at h3
  omega

/-- The bound is attained: one holder with `10`, one with `0`, one step moves `5`, and
    `2 · 5² = 1 · 50`. -/
theorem ex_runVolume_bound_attained :
    2 * (runVolume 0 (fun _ => (true, false)) (fun b => if b then 10 else 0) 1 *
      runVolume 0 (fun _ => (true, false)) (fun b => if b then 10 else 0) 1) =
    productiveCount 0 (fun _ => (true, false)) (fun b => if b then 10 else 0) 1 *
      excessPotential [true, false] (fun b => if b then 10 else 0) := by decide

end Volume

section VolumeEquality

variable {ι : Type u} [DecidableEq ι]

/-!
## When the volume bound is tight

`runVolume_sq_le` says `V² ≤ m · Σd²`. Equality holds exactly when every productive step
moved the mean amount, `m · d_k = V`, which is to say when they all moved the same amount.
-/

/-- The amount moved at step `k` of a run. -/
def stepAmount (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (k : Nat) : Nat :=
  shiftAmount c (run c s f k) (s k).1 (s k).2

theorem runVolume_succ (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    runVolume c s f (t + 1) = runVolume c s f t + stepAmount c s f t := rfl

theorem runSqVolume_succ (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    runSqVolume c s f (t + 1) =
      runSqVolume c s f t + stepAmount c s f t * stepAmount c s f t := rfl

theorem productiveCount_succ (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    productiveCount c s f (t + 1) =
      productiveCount c s f t + (if 0 < stepAmount c s f t then 1 else 0) := rfl

/-- `x² + y² ≤ 2xy` forces `x = y`. -/
theorem eq_of_sq_add_sq_le (x y : Nat) (h : x * x + y * y ≤ 2 * (x * y)) : x = y := by
  rcases Nat.le_total x y with hxy | hxy
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have e1 : (x + r) * (x + r) = x * x + 2 * (x * r) + r * r := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm r x]
      omega
    have e2 : x * (x + r) = x * x + x * r := Nat.mul_add _ _ _
    rw [e1, e2] at h
    rcases Nat.eq_zero_or_pos r with h0 | hp
    · omega
    · have := Nat.mul_pos hp hp
      omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have e1 : (y + r) * (y + r) = y * y + 2 * (y * r) + r * r := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm r y]
      omega
    have e2 : (y + r) * y = y * y + y * r := by
      rw [Nat.add_mul, Nat.mul_comm r y]
    rw [e1, e2] at h
    rcases Nat.eq_zero_or_pos r with h0 | hp
    · omega
    · have := Nat.mul_pos hp hp
      omega

/-- The weighted bound with one productive step's own slack kept on the left. -/
theorem runVolume_weighted_slack (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (A B : Nat) :
    ∀ t k, k < t → 0 < stepAmount c s f k →
      2 * (A * B * runVolume c s f t) +
          (A * A + B * stepAmount c s f k * (B * stepAmount c s f k)) ≤
        A * A * productiveCount c s f t + B * B * runSqVolume c s f t +
          2 * (A * (B * stepAmount c s f k))
  | 0, k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | t + 1, k, hk, hpos => by
      rw [runVolume_succ, runSqVolume_succ, productiveCount_succ]
      have hw := runVolume_weighted c s f A B t
      have e1 : ∀ d : Nat, B * d * (B * d) = B * B * (d * d) := by
        intro d
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm _ B]
      have e2 : ∀ d : Nat, A * (B * d) = A * B * d := fun d => (Nat.mul_assoc _ _ _).symm
      by_cases hkt : k = t
      · rw [hkt] at hpos ⊢
        rw [if_pos' hpos, e1, e2]
        simp only [Nat.mul_add, Nat.mul_one]
        omega
      · have ih := runVolume_weighted_slack c s f A B t k (by omega) hpos
        by_cases hPos : 0 < stepAmount c s f t
        · rw [if_pos' hPos]
          have h2 := two_mul_le_sq_add_sq A (B * stepAmount c s f t)
          rw [e1, e2] at h2
          simp only [Nat.mul_add, Nat.mul_one]
          omega
        · have h0 : stepAmount c s f t = 0 := by omega
          rw [if_neg' hPos, h0]
          simpa only [Nat.add_zero, Nat.mul_zero] using ih

/-- If the Cauchy–Schwarz bound is met, every productive step moved the mean amount:
    `m · d_k = V`. -/
theorem stepAmount_eq_of_runVolume_sq_eq (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat)
    (h : runVolume c s f t * runVolume c s f t =
      productiveCount c s f t * runSqVolume c s f t)
    {k : Nat} (hk : k < t) (hpos : 0 < stepAmount c s f k) :
    productiveCount c s f t * stepAmount c s f k = runVolume c s f t := by
  have hs := runVolume_weighted_slack c s f (runVolume c s f t) (productiveCount c s f t)
    t k hk hpos
  have e1 : runVolume c s f t * runVolume c s f t * productiveCount c s f t =
      productiveCount c s f t * (runVolume c s f t * runVolume c s f t) := Nat.mul_comm _ _
  have e2 : productiveCount c s f t * productiveCount c s f t * runSqVolume c s f t =
      productiveCount c s f t * (productiveCount c s f t * runSqVolume c s f t) :=
    Nat.mul_assoc _ _ _
  have e3 : runVolume c s f t * productiveCount c s f t * runVolume c s f t =
      productiveCount c s f t * (runVolume c s f t * runVolume c s f t) := by
    rw [Nat.mul_comm (runVolume c s f t) (productiveCount c s f t), Nat.mul_assoc]
  rw [e1, e2, ← h, e3] at hs
  exact (eq_of_sq_add_sq_le _ _ (by omega)).symm

/-- If every productive step satisfies `M · d_k = W`, then `W · V = M · Σd²`. -/
theorem runVolume_mul_eq_of_uniform (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (M W : Nat) :
    ∀ t, (∀ k, k < t → 0 < stepAmount c s f k → M * stepAmount c s f k = W) →
      W * runVolume c s f t = M * runSqVolume c s f t
  | 0, _ => by
      show W * 0 = M * 0
      rw [Nat.mul_zero, Nat.mul_zero]
  | t + 1, h => by
      have ih := runVolume_mul_eq_of_uniform c s f M W t (fun k hk => h k (by omega))
      rw [runVolume_succ, runSqVolume_succ, Nat.mul_add, Nat.mul_add, ih]
      by_cases hPos : 0 < stepAmount c s f t
      · have hk := h t (by omega) hPos
        rw [← hk, Nat.mul_assoc]
      · have h0 : stepAmount c s f t = 0 := by omega
        simp only [h0, Nat.mul_zero]

/-- **When the bound is tight.** `V² = m · Σd²` exactly when every productive step moved the
    mean amount, `m · d_k = V`: that is, when all productive steps moved the same amount. -/
theorem runVolume_sq_eq_iff (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    runVolume c s f t * runVolume c s f t = productiveCount c s f t * runSqVolume c s f t ↔
      ∀ k, k < t → 0 < stepAmount c s f k →
        productiveCount c s f t * stepAmount c s f k = runVolume c s f t := by
  constructor
  · intro h k hk hpos
    exact stepAmount_eq_of_runVolume_sq_eq c s f t h hk hpos
  · intro h
    exact runVolume_mul_eq_of_uniform c s f _ _ t h

end VolumeEquality

end CosmicCovenant.Abstract
