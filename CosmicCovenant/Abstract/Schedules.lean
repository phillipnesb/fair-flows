import CosmicCovenant.Abstract.Sweep

/-!
# Guarded moves in any order

A step sequence `s : ℕ → ι × ι` says which pair makes a guarded move at each time, in any order at
all. `run c s f t` is the state after `t` steps. A step is *productive* if it moves something, and
`productiveCount c s f t` counts the productive steps before time `t`.

For every order and every start, with `E` the starting excess:

* the total is conserved (`run_sumOver`) and the floor is kept account by account (`run_floor`);
* at most `E / 2` steps are productive (`productiveCount_le`);
* `V` units moved in `m` productive steps satisfy `2V² ≤ m · E` (`two_runVolume_sq_le`), and
  `two_runVolume_sq_eq_iff` says when this is an equality.

If every pair of a list keeps coming back, there is a time at which all of them are settled:

* at the latest `(E / 2) · W`, if each comes back within every `W` steps (`windowed_run_settles`);
* with no bound on that time, if there is none on the wait (`recurrent_run_settles`).

The state then never changes again if no other pair is used. A step on another pair can unsettle
it.

**Credits.** These are variants of known facts about discrete load balancing. That a move of `d`
units across a gap of at least `2d` lowers the potential by at least `2 d²` is Lemma 1 of Dinitz,
Dolev and Kumar (2020, arXiv:2010.02486v1); the count of productive steps is in Appendix B of
Kashyap, Başar and Srikant (Automatica 43, 1192, 2007), who also use schedules with a window
(Section 4.2). We did not find the case of equality in `2V² ≤ m · E` stated elsewhere.
-/

universe u

namespace CosmicCovenant.Abstract

section Runs

variable {ι : Type u} [DecidableEq ι]

/-- State after `t` steps of the step sequence `s`. -/
def run (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → (ι → Nat)
  | 0 => f
  | t + 1 => guardedShift c (run c s f t) (s t).1 (s t).2

/-- The amount moved at step `t` of a run. -/
def stepAmount (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) : Nat :=
  shiftAmount c (run c s f t) (s t).1 (s t).2

/-- Number of productive steps before time `t`: those that move a positive amount. -/
def productiveCount (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => productiveCount c s f t + (if 0 < stepAmount c s f t then 1 else 0)

/-- The step sequence only uses indices in `L`. -/
def RunSupported (L : List ι) (s : Nat → ι × ι) : Prop :=
  ∀ t, (s t).1 ∈ L ∧ (s t).2 ∈ L

/-- In any order, the total is conserved. -/
theorem run_sumOver {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) : ∀ t, sumOver L (run c s f t) = sumOver L f
  | 0 => rfl
  | t + 1 => by
      show sumOver L (guardedShift c (run c s f t) (s t).1 (s t).2) = sumOver L f
      rw [sumOver_guardedShift hL c _ (hs t).1 (hs t).2]
      exact run_sumOver hL c s hs f t

/-- In any order, the floor is kept account by account: at every time account `k` holds at least
    `min c (f k)`, whatever the others hold. -/
theorem run_floor (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (k : ι) :
    ∀ t, min c (f k) ≤ run c s f t k
  | 0 => Nat.min_le_right _ _
  | t + 1 => by
      have ih := run_floor c s f k t
      have h := guardedShift_floor c (run c s f t) (s t).1 (s t).2 k
      show min c (f k) ≤ guardedShift c (run c s f t) (s t).1 (s t).2 k
      omega

/-- In any order, if everyone starts at or above the floor, it never comes into play: the run with
    floor `c` is the run with floor `0`. -/
theorem run_floor_idle {L : List ι} (c : Nat) (s : Nat → ι × ι) (hs : RunSupported L s)
    (f : ι → Nat) (hf : ∀ i ∈ L, c ≤ f i) : ∀ t, run c s f t = run 0 s f t
  | 0 => rfl
  | t + 1 => by
      have ih := run_floor_idle c s hs f hf t
      have hv : c ≤ run c s f t (s t).2 := by
        have h1 := run_floor c s f (s t).2 t
        have h2 := hf _ (hs t).2
        omega
      show guardedShift c (run c s f t) (s t).1 (s t).2 =
        guardedShift 0 (run 0 s f t) (s t).1 (s t).2
      rw [← ih]
      unfold guardedShift
      rw [shiftAmount_eq_halfGap c _ _ _ hv, shiftAmount_eq_halfGap 0 _ _ _ (Nat.zero_le _)]

theorem run_succ_of_unproductive (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat)
    (h : stepAmount c s f t = 0) : run c s f (t + 1) = run c s f t :=
  (guardedShift_eq_self_iff c _ _ _).2 h

/-- Each productive step lowers the excess by at least `2`:
    `E(after t steps) + 2 · productive steps ≤ E(start)`. -/
theorem excessPotential_run_add {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) :
    ∀ t, excessPotential L (run c s f t) + 2 * productiveCount c s f t ≤ excessPotential L f
  | 0 => Nat.le_refl _
  | t + 1 => by
      have ih := excessPotential_run_add hL c s hs f t
      show excessPotential L (run c s f (t + 1)) +
          2 * (productiveCount c s f t + (if 0 < stepAmount c s f t then 1 else 0)) ≤ _
      by_cases hPos : 0 < stepAmount c s f t
      · have hd : excessPotential L (run c s f (t + 1)) + 2 ≤ excessPotential L (run c s f t) :=
          excessPotential_guardedShift_drop hL c (run c s f t) (hs t).1 (hs t).2 hPos
        rw [if_pos' hPos]
        omega
      · rw [if_neg' hPos, run_succ_of_unproductive c s f t (by omega)]
        omega

/-- **Any order, bounded work.** However the steps are chosen, at most `E / 2` of them are
    productive, where `E` is the starting excess. -/
theorem productiveCount_le {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (t : Nat) :
    productiveCount c s f t ≤ excessPotential L f / 2 := by
  have h := excessPotential_run_add hL c s hs f t
  omega

theorem productiveCount_mono (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    ∀ i, productiveCount c s f t ≤ productiveCount c s f (t + i)
  | 0 => Nat.le_refl _
  | i + 1 => Nat.le_trans (productiveCount_mono c s f t i) (Nat.le_add_right _ _)

-- In a window where the count does not grow, no step moves anything.
theorem unproductive_of_stall (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (a m : Nat)
    (hstall : productiveCount c s f (a + m) = productiveCount c s f a) {i : Nat} (hi : i < m) :
    stepAmount c s f (a + i) = 0 := by
  have h1 := productiveCount_mono c s f a i
  have h2 := productiveCount_mono c s f (a + i + 1) (m - i - 1)
  have he : a + i + 1 + (m - i - 1) = a + m := by omega
  rw [he] at h2
  have hstep : productiveCount c s f (a + i + 1) = productiveCount c s f (a + i) +
      (if 0 < stepAmount c s f (a + i) then 1 else 0) := rfl
  by_cases hPos : 0 < stepAmount c s f (a + i)
  · rw [if_pos' hPos] at hstep
    omega
  · omega

-- In a window where the count does not grow, the state does not change.
theorem run_const_of_stall (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (a m : Nat)
    (hstall : productiveCount c s f (a + m) = productiveCount c s f a) :
    ∀ i, i ≤ m → run c s f (a + i) = run c s f a
  | 0, _ => rfl
  | i + 1, hi => by
      show run c s f (a + i + 1) = run c s f a
      rw [run_succ_of_unproductive c s f (a + i)
        (unproductive_of_stall c s f a m hstall (by omega))]
      exact run_const_of_stall c s f a m hstall i (by omega)

/-- If every pair used from time `T` on is settled at time `T`, the state does not change after
    `T`. -/
theorem run_stays_of_settled (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (T : Nat)
    (hb : ∀ t, T ≤ t →
      run c s f T (s t).1 ≤ c ∨ run c s f T (s t).1 ≤ run c s f T (s t).2 + 1) :
    ∀ t, T ≤ t → run c s f t = run c s f T := by
  have key : ∀ i, run c s f (T + i) = run c s f T := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
        show run c s f (T + i + 1) = run c s f T
        rw [run_succ_of_unproductive c s f (T + i), ih]
        unfold stepAmount
        rw [ih]
        exact (shiftAmount_eq_zero_iff_stuck_or_close c _ _ _).2 (hb (T + i) (Nat.le_add_right T i))
  intro t ht
  have h := key (t - T)
  rwa [Nat.add_sub_cancel' ht] at h

/-- **Settling when every pair comes back within `W` steps.** Let every pair of `pairs` occur in
    every `W` consecutive steps; other pairs may be used in between, and the start is arbitrary. At
    some time `T ≤ (E / 2) · W` every pair `(u, v)` of `pairs` is settled: `u` holds at most `c`, or
    at most one unit more than `v`. If no other pair is ever used, the state does not change after
    `T`. -/
theorem windowed_run_settles {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (pairs : List (ι × ι)) (W : Nat)
    (hW : ∀ t, ∀ e ∈ pairs, ∃ i, i < W ∧ s (t + i) = e) :
    ∃ T, T ≤ excessPotential L f / 2 * W ∧
      (∀ e ∈ pairs, run c s f T e.1 ≤ c ∨ run c s f T e.1 ≤ run c s f T e.2 + 1) ∧
      ((∀ t, s t ∈ pairs) → ∀ t, T ≤ t → run c s f t = run c s f T) := by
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
  have hset : ∀ e ∈ pairs,
      run c s f (j * W) e.1 ≤ c ∨ run c s f (j * W) e.1 ≤ run c s f (j * W) e.2 + 1 := by
    intro e he
    obtain ⟨i, hi, hsi⟩ := hW (j * W) e he
    have h0 := unproductive_of_stall c s f (j * W) W hstall' hi
    unfold stepAmount at h0
    rw [run_const_of_stall c s f (j * W) W hstall' i (Nat.le_of_lt hi), hsi] at h0
    exact (shiftAmount_eq_zero_iff_stuck_or_close c _ e.1 e.2).1 h0
  exact ⟨j * W, Nat.mul_le_mul_right W (Nat.le_of_lt_succ hj), hset,
    fun hsp => run_stays_of_settled c s f _ (fun t _ => hset _ (hsp t))⟩

/-- **Settling when every pair keeps coming back.** Let every pair of `pairs` always occur again,
    with no bound on the wait; other pairs may be used in between, and the start is arbitrary. At
    some time `T`, on which there is then no bound either, every pair `(u, v)` of `pairs` is
    settled: `u` holds at most `c`, or at most one unit more than `v`. If no other pair is ever
    used, the state does not change after `T`. -/
theorem recurrent_run_settles {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (pairs : List (ι × ι))
    (hrec : ∀ t, ∀ e ∈ pairs, ∃ i, s (t + i) = e) :
    ∃ T, (∀ e ∈ pairs, run c s f T e.1 ≤ c ∨ run c s f T e.1 ≤ run c s f T e.2 + 1) ∧
      ((∀ t, s t ∈ pairs) → ∀ t, T ≤ t → run c s f t = run c s f T) := by
  -- While some pair is unsettled, a productive step is still to come ...
  have next : ∀ t, (∀ e ∈ pairs, run c s f t e.1 ≤ c ∨ run c s f t e.1 ≤ run c s f t e.2 + 1) ∨
      ∃ t', productiveCount c s f t < productiveCount c s f t' := by
    intro t
    rcases forall_mem_or_exists
      (fun e : ι × ι => run c s f t e.1 ≤ c ∨ run c s f t e.1 ≤ run c s f t e.2 + 1) pairs
      with h | ⟨e, he, hbad⟩
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := hrec t e he
      refine Or.inr ⟨t + (i + 1), ?_⟩
      have hmono := productiveCount_mono c s f t (i + 1)
      by_cases hstall : productiveCount c s f (t + (i + 1)) = productiveCount c s f t
      · exfalso
        have h0 := unproductive_of_stall c s f t (i + 1) hstall (Nat.lt_succ_self i)
        unfold stepAmount at h0
        rw [run_const_of_stall c s f t (i + 1) hstall i (Nat.le_succ i), hi] at h0
        exact hbad ((shiftAmount_eq_zero_iff_stuck_or_close c _ e.1 e.2).1 h0)
      · omega
  -- ... and at most `E / 2` steps are productive.
  have key : ∀ b t, excessPotential L f / 2 ≤ productiveCount c s f t + b →
      ∃ T, ∀ e ∈ pairs, run c s f T e.1 ≤ c ∨ run c s f T e.1 ≤ run c s f T e.2 + 1 := by
    intro b
    induction b with
    | zero =>
        intro t hb
        rcases next t with h | ⟨t', h⟩
        · exact ⟨t, h⟩
        · have := productiveCount_le hL c s hs f t'
          exact absurd h (by omega)
    | succ b ih =>
        intro t hb
        rcases next t with h | ⟨t', h⟩
        · exact ⟨t, h⟩
        · exact ih t' (by omega)
  obtain ⟨T, hT⟩ := key (excessPotential L f / 2) 0 (Nat.le_add_left _ _)
  exact ⟨T, hT, fun hsp => run_stays_of_settled c s f T (fun t _ => hT _ (hsp t))⟩

-- A step on another pair can unsettle a pair. With amounts (3, 2, 0) and floor 0 nothing moves from
-- 0 to 1; a move from 1 to 2 gives (3, 1, 1), and then something does.
example : shiftAmount 0 (fun i => if i = 0 then 3 else if i = 1 then 2 else 0) (0 : Nat) 1 = 0 ∧
    [0, 1, 2].map (guardedShift 0 (fun i => if i = 0 then 3 else if i = 1 then 2 else 0) (1 : Nat) 2)
      = [3, 1, 1] ∧
    0 < shiftAmount 0
      (guardedShift 0 (fun i => if i = 0 then 3 else if i = 1 then 2 else 0) (1 : Nat) 2) 0 1 := by
  decide

theorem fair_run_reaches_balanced {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (hf : ∀ i ∈ L, c ≤ f i) (pairs : List (ι × ι)) (W : Nat)
    (hW : ∀ t, ∀ e ∈ pairs, ∃ i, i < W ∧ s (t + i) = e) :
    ∃ T, T ≤ excessPotential L f / 2 * W ∧
      ∀ e ∈ pairs, run c s f T e.1 ≤ run c s f T e.2 + 1 := by
  obtain ⟨T, hT, hset, _⟩ := windowed_run_settles hL c s hs f pairs W hW
  refine ⟨T, hT, fun e he => ?_⟩
  obtain ⟨i, _, hi⟩ := hW 0 e he
  have h1 := hf e.2 (hi ▸ (hs (0 + i)).2)
  have h2 := run_floor c s f e.2 T
  rcases hset e he with h | h <;> omega

end Runs

section Volume

/-!
## Volume against moves

`runVolume` is the total amount moved in the first `t` steps of a run and `runSqVolume` the sum of
the squares of those amounts. The excess pays for the squares, and the Cauchy–Schwarz inequality
over the productive steps turns that into a bound on the volume.
-/

variable {ι : Type u} [DecidableEq ι]

/-- Total amount moved in the first `t` steps. -/
def runVolume (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => runVolume c s f t + stepAmount c s f t

/-- Sum of the squares of the amounts moved in the first `t` steps. -/
def runSqVolume (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => runSqVolume c s f t + stepAmount c s f t * stepAmount c s f t

/-- The productive steps before time `t`, latest first. -/
def productiveSteps (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : Nat → List Nat
  | 0 => []
  | t + 1 =>
      if 0 < stepAmount c s f t then t :: productiveSteps c s f t else productiveSteps c s f t

theorem productiveSteps_succ_pos {c : Nat} {s : Nat → ι × ι} {f : ι → Nat} {t : Nat}
    (h : 0 < stepAmount c s f t) :
    productiveSteps c s f (t + 1) = t :: productiveSteps c s f t :=
  if_pos' h

theorem productiveSteps_succ_neg {c : Nat} {s : Nat → ι × ι} {f : ι → Nat} {t : Nat}
    (h : ¬0 < stepAmount c s f t) :
    productiveSteps c s f (t + 1) = productiveSteps c s f t :=
  if_neg' h

theorem mem_productiveSteps (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (k : Nat) : ∀ t,
    k ∈ productiveSteps c s f t ↔ k < t ∧ 0 < stepAmount c s f k
  | 0 => ⟨fun h => (nomatch h), fun h => absurd h.1 (Nat.not_lt_zero k)⟩
  | t + 1 => by
      have ih := mem_productiveSteps c s f k t
      by_cases hp : 0 < stepAmount c s f t
      · rw [productiveSteps_succ_pos hp]
        constructor
        · intro h
          rcases List.mem_cons.mp h with rfl | h'
          · exact ⟨Nat.lt_succ_self _, hp⟩
          · exact ⟨Nat.lt_succ_of_lt (ih.1 h').1, (ih.1 h').2⟩
        · intro h
          rcases Nat.lt_or_ge k t with hlt | hge
          · exact List.mem_cons.mpr (Or.inr (ih.2 ⟨hlt, h.2⟩))
          · exact List.mem_cons.mpr (Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h.1) hge))
      · rw [productiveSteps_succ_neg hp]
        constructor
        · intro h
          exact ⟨Nat.lt_succ_of_lt (ih.1 h).1, (ih.1 h).2⟩
        · intro h
          rcases Nat.lt_or_ge k t with hlt | hge
          · exact ih.2 ⟨hlt, h.2⟩
          · have hkt : k = t := Nat.le_antisymm (Nat.le_of_lt_succ h.1) hge
            exact absurd (hkt ▸ h.2) hp

-- The three counters are the length and the two sums over the productive steps.
theorem productiveSteps_spec (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : ∀ t,
    (productiveSteps c s f t).length = productiveCount c s f t ∧
      sumOver (productiveSteps c s f t) (stepAmount c s f) = runVolume c s f t ∧
      sqSumOver (productiveSteps c s f t) (stepAmount c s f) = runSqVolume c s f t
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => by
      obtain ⟨h1, h2, h3⟩ := productiveSteps_spec c s f t
      unfold productiveCount runVolume runSqVolume
      by_cases hp : 0 < stepAmount c s f t
      · rw [productiveSteps_succ_pos hp, List.length_cons, sumOver_cons, sqSumOver_cons, h1, h2, h3,
          if_pos' hp]
        exact ⟨rfl, Nat.add_comm _ _, Nat.add_comm _ _⟩
      · have h0 : stepAmount c s f t = 0 := by omega
        rw [productiveSteps_succ_neg hp, h1, h2, h3, if_neg' hp, h0]
        exact ⟨rfl, rfl, rfl⟩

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

theorem sqSumOver_run_add_runSqVolume {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) :
    ∀ t, sqSumOver L (run c s f t) + 2 * runSqVolume c s f t ≤ sqSumOver L f
  | 0 => Nat.le_refl _
  | t + 1 => by
      have ih := sqSumOver_run_add_runSqVolume hL c s hs f t
      have hstep : sqSumOver L (run c s f (t + 1)) + 2 * (stepAmount c s f t * stepAmount c s f t) ≤
          sqSumOver L (run c s f t) :=
        sqSumOver_guardedShift_add_sq hL c (run c s f t) (hs t).1 (hs t).2
      show sqSumOver L (run c s f (t + 1)) +
          2 * (runSqVolume c s f t + stepAmount c s f t * stepAmount c s f t) ≤ _
      omega

/-- **The excess pays for the squares.** In any order, the excess still left plus twice the sum of
    the squares of the amounts moved is at most the starting excess. -/
theorem excessPotential_run_add_runSqVolume {L : List ι} (hL : L.Nodup) (c : Nat)
    (s : Nat → ι × ι) (hs : RunSupported L s) (f : ι → Nat) (t : Nat) :
    excessPotential L (run c s f t) + 2 * runSqVolume c s f t ≤ excessPotential L f := by
  have h := sqSumOver_run_add_runSqVolume hL c s hs f t
  have he := excessPotential_add_sqSumOver (run_sumOver hL c s hs f t)
  omega

/-- The Cauchy–Schwarz inequality over the productive steps: `V² ≤ m · Σ d²`, where `m` productive
    steps moved the amounts `d` and `V = Σ d`. -/
theorem runVolume_sq_le (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    runVolume c s f t * runVolume c s f t ≤ productiveCount c s f t * runSqVolume c s f t := by
  obtain ⟨h1, h2, h3⟩ := productiveSteps_spec c s f t
  rw [← h1, ← h2, ← h3]
  exact sq_sumOver_le _ _

/-- **Volume against moves.** In any order, `2V² ≤ m · E`: twice the square of the total amount
    moved is at most the number of productive steps times the starting excess. -/
theorem two_runVolume_sq_le {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (t : Nat) :
    2 * (runVolume c s f t * runVolume c s f t) ≤
      productiveCount c s f t * excessPotential L f := by
  have h1 := runVolume_sq_le c s f t
  have h2 := excessPotential_run_add_runSqVolume hL c s hs f t
  have h3 := Nat.mul_le_mul_left (productiveCount c s f t)
    (Nat.le_trans (Nat.le_add_left _ _) h2)
  rw [Nat.mul_left_comm] at h3
  omega

/-! ### When these bounds are equalities -/

/-- `V² = m · Σ d²` exactly when all productive steps moved the same amount. -/
theorem runVolume_sq_eq_iff (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    runVolume c s f t * runVolume c s f t = productiveCount c s f t * runSqVolume c s f t ↔
      ∀ j k, j < t → k < t → 0 < stepAmount c s f j → 0 < stepAmount c s f k →
        stepAmount c s f j = stepAmount c s f k := by
  obtain ⟨h1, h2, h3⟩ := productiveSteps_spec c s f t
  rw [← h1, ← h2, ← h3, sq_sumOver_eq_iff]
  constructor
  · intro h j k hj hk hpj hpk
    exact h j ((mem_productiveSteps c s f j t).2 ⟨hj, hpj⟩) k
      ((mem_productiveSteps c s f k t).2 ⟨hk, hpk⟩)
  · intro h j hj k hk
    have hj' := (mem_productiveSteps c s f j t).1 hj
    have hk' := (mem_productiveSteps c s f k t).1 hk
    exact h j k hj'.1 hk'.1 hj'.2 hk'.2

-- One guarded move spends exactly `2d²` when it moves nothing or leaves its two accounts equal.
theorem sqSumOver_guardedShift_add_sq_eq_iff {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (guardedShift c f u v) + 2 * (shiftAmount c f u v * shiftAmount c f u v) =
      sqSumOver L f ↔
        (0 < shiftAmount c f u v → guardedShift c f u v u = guardedShift c f u v v) := by
  by_cases huv : u = v
  · subst huv
    rw [guardedShift_self, shiftAmount_self]
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  · have hAdd := sqSumOver_shift_add hL f hu hv huv (shiftAmount c f u v)
    have hgap := two_shiftAmount_le_gap c f u v
    have hId := sq_transfer (f u) (f v) (shiftAmount c f u v) (by omega)
    have hassoc : 2 * shiftAmount c f u v * (f u - f v - shiftAmount c f u v) =
        2 * (shiftAmount c f u v * (f u - f v - shiftAmount c f u v)) := Nat.mul_assoc 2 _ _
    have hexact : sqSumOver L (guardedShift c f u v) +
        2 * (shiftAmount c f u v * (f u - f v - shiftAmount c f u v)) = sqSumOver L f := by
      show sqSumOver L (shift f u v (shiftAmount c f u v)) + _ = _
      omega
    rw [guardedShift_source, guardedShift_target c f huv]
    constructor
    · intro h hpos
      have hmul : shiftAmount c f u v * (f u - f v - shiftAmount c f u v) =
          shiftAmount c f u v * shiftAmount c f u v := by omega
      have := Nat.eq_of_mul_eq_mul_left hpos hmul
      omega
    · intro h
      rcases Nat.eq_zero_or_pos (shiftAmount c f u v) with h0 | hpos
      · rw [h0, Nat.zero_mul] at hexact ⊢
        exact hexact
      · have he := h hpos
        have hd : f u - f v - shiftAmount c f u v = shiftAmount c f u v := by omega
        rw [hd] at hexact
        exact hexact

theorem sqSumOver_run_add_runSqVolume_eq_iff {L : List ι} (hL : L.Nodup) (c : Nat)
    (s : Nat → ι × ι) (hs : RunSupported L s) (f : ι → Nat) : ∀ t,
    sqSumOver L (run c s f t) + 2 * runSqVolume c s f t = sqSumOver L f ↔
      ∀ k, k < t → 0 < stepAmount c s f k →
        run c s f (k + 1) (s k).1 = run c s f (k + 1) (s k).2
  | 0 => ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | t + 1 => by
      have ih := sqSumOver_run_add_runSqVolume_eq_iff hL c s hs f t
      have hle := sqSumOver_run_add_runSqVolume hL c s hs f t
      have hstep : sqSumOver L (run c s f (t + 1)) + 2 * (stepAmount c s f t * stepAmount c s f t) ≤
          sqSumOver L (run c s f t) :=
        sqSumOver_guardedShift_add_sq hL c (run c s f t) (hs t).1 (hs t).2
      have hiff : sqSumOver L (run c s f (t + 1)) +
          2 * (stepAmount c s f t * stepAmount c s f t) = sqSumOver L (run c s f t) ↔
          (0 < stepAmount c s f t → run c s f (t + 1) (s t).1 = run c s f (t + 1) (s t).2) :=
        sqSumOver_guardedShift_add_sq_eq_iff hL c (run c s f t) (hs t).1 (hs t).2
      show sqSumOver L (run c s f (t + 1)) +
          2 * (runSqVolume c s f t + stepAmount c s f t * stepAmount c s f t) = _ ↔ _
      constructor
      · intro h k hk hpos
        rcases Nat.lt_or_ge k t with hlt | hge
        · exact ih.1 (by omega) k hlt hpos
        · have hkt : k = t := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
          subst hkt
          exact hiff.1 (by omega) hpos
      · intro h
        have h1 := ih.2 (fun k hk => h k (Nat.lt_succ_of_lt hk))
        have h2 := hiff.2 (h t (Nat.lt_succ_self t))
        omega

/-- **When the volume bound is an equality.** `2V² = m · E` exactly when nothing moved, or all of
    this holds: the productive steps all moved the same amount, each left its two accounts equal,
    and at the end all accounts of `L` are equal. -/
theorem two_runVolume_sq_eq_iff {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (t : Nat) :
    2 * (runVolume c s f t * runVolume c s f t) = productiveCount c s f t * excessPotential L f ↔
      productiveCount c s f t = 0 ∨
        ((∀ j k, j < t → k < t → 0 < stepAmount c s f j → 0 < stepAmount c s f k →
            stepAmount c s f j = stepAmount c s f k) ∧
          (∀ k, k < t → 0 < stepAmount c s f k →
            run c s f (k + 1) (s k).1 = run c s f (k + 1) (s k).2) ∧
          ∀ i ∈ L, ∀ j ∈ L, run c s f t i = run c s f t j) := by
  have hcs := runVolume_sq_le c s f t
  have hpay := excessPotential_run_add_runSqVolume hL c s hs f t
  have hdiff := excessPotential_add_sqSumOver (run_sumOver hL c s hs f t)
  rw [← runVolume_sq_eq_iff, ← sqSumOver_run_add_runSqVolume_eq_iff hL c s hs f t,
    ← excessPotential_eq_zero_iff]
  rcases Nat.eq_zero_or_pos (productiveCount c s f t) with hm | hm
  · constructor
    · intro _
      exact Or.inl hm
    · intro _
      rw [hm, Nat.zero_mul] at hcs ⊢
      omega
  · have hmul := Nat.mul_le_mul_left (productiveCount c s f t) hpay
    rw [Nat.mul_add, Nat.mul_left_comm _ 2] at hmul
    constructor
    · intro h
      have h0 : productiveCount c s f t * excessPotential L (run c s f t) = 0 := by omega
      have h1 : excessPotential L (run c s f t) = 0 := by
        rcases Nat.mul_eq_zero.mp h0 with hz | hz
        · omega
        · exact hz
      have h2 : productiveCount c s f t * (2 * runSqVolume c s f t) =
          productiveCount c s f t * excessPotential L f := by
        rw [Nat.mul_left_comm]
        omega
      have h3 := Nat.eq_of_mul_eq_mul_left hm h2
      exact Or.inr ⟨by omega, by omega, h1⟩
    · intro h
      rcases h with h | ⟨h1, h2, h3⟩
      · omega
      · have h4 : excessPotential L f = 2 * runSqVolume c s f t := by omega
        rw [h4, h1, Nat.mul_left_comm]

-- One holder with 10, one with 0, one step moving 5: `2 · 5² = 1 · 50`, an equality.
example :
    2 * (runVolume 0 (fun _ => (true, false)) (fun b => if b then 10 else 0) 1 *
      runVolume 0 (fun _ => (true, false)) (fun b => if b then 10 else 0) 1) =
    productiveCount 0 (fun _ => (true, false)) (fun b => if b then 10 else 0) 1 *
      excessPotential [true, false] (fun b => if b then 10 else 0) := by decide

end Volume

end CosmicCovenant.Abstract
