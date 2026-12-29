import CosmicCovenant.Algebra
import CosmicCovenant.Abstract.Quadratic

/-!
# Finite sums over a list of accounts

`sumOver L f = Σ_{i ∈ L} f i` and the quadratic potential `sqSumOver L f = Σ_{i ∈ L} (f i)²`.

The workhorse is the **local update lemma** (`sumOver_update_one`, `sumOver_update_two`), for a
duplicate-free list: if `g` agrees with `f` outside one or two listed coordinates, the two sums
differ only by the values at those coordinates. Conservation, potential bookkeeping and
perturbation accounting are all instances.

Also here: `(Σ f)² ≤ |L| · Σ f²`, with equality exactly when all listed amounts are equal (the
Cauchy–Schwarz inequality with one of its two sequences constant), and the excess of `Σ f²` over
`⌊(Σ f)² / |L|⌋`, which bounds how long sharing can go on.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Sums

variable {ι : Type u}

/-- `Σ_{i ∈ L} f i`. An index listed twice is counted twice. -/
def sumOver (L : List ι) (f : ι → Nat) : Nat := foldSum (L.map f)

/-- `Σ_{i ∈ L} (f i)²`, the quadratic potential. -/
def sqSumOver (L : List ι) (f : ι → Nat) : Nat := sumOver L (fun i => f i * f i)

theorem sumOver_nil (f : ι → Nat) : sumOver [] f = 0 := rfl

theorem sumOver_cons (x : ι) (L : List ι) (f : ι → Nat) :
    sumOver (x :: L) f = f x + sumOver L f :=
  foldSum_cons _ _

theorem sqSumOver_cons (x : ι) (L : List ι) (f : ι → Nat) :
    sqSumOver (x :: L) f = f x * f x + sqSumOver L f :=
  sumOver_cons _ _ _

theorem sumOver_perm {L L' : List ι} (h : L.Perm L') (f : ι → Nat) :
    sumOver L f = sumOver L' f :=
  foldSum_perm (h.map f)

theorem sqSumOver_perm {L L' : List ι} (h : L.Perm L') (f : ι → Nat) :
    sqSumOver L f = sqSumOver L' f :=
  sumOver_perm h _

theorem sumOver_add (L : List ι) (f g : ι → Nat) :
    sumOver L (fun k => f k + g k) = sumOver L f + sumOver L g :=
  foldSum_add L f g

theorem sumOver_congr (L : List ι) {f g : ι → Nat} (h : ∀ x ∈ L, f x = g x) :
    sumOver L f = sumOver L g :=
  foldSum_pointwise_eq L f g h

theorem sumOver_const (L : List ι) (m : Nat) : sumOver L (fun _ => m) = L.length * m := by
  induction L with
  | nil => exact (Nat.zero_mul m).symm
  | cons _ rest ih =>
      rw [sumOver_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem sumOver_zero (L : List ι) : sumOver L (fun _ => 0) = 0 := by
  rw [sumOver_const, Nat.mul_zero]

theorem sumOver_mul_left (L : List ι) (a : Nat) (f : ι → Nat) :
    sumOver L (fun k => a * f k) = a * sumOver L f := by
  induction L with
  | nil => exact (Nat.mul_zero a).symm
  | cons x rest ih => rw [sumOver_cons, sumOver_cons, ih, Nat.mul_add]

/-- Pointwise `≤` lifts to sums. -/
theorem sumOver_le (L : List ι) {f g : ι → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    sumOver L f ≤ sumOver L g :=
  foldSum_pointwise_le L f g h

theorem length_mul_le_sumOver {L : List ι} {c : Nat} {f : ι → Nat} (h : ∀ i ∈ L, c ≤ f i) :
    L.length * c ≤ sumOver L f := by
  rw [← sumOver_const L c]
  exact sumOver_le L h

theorem le_sumOver_of_mem (g : ι → Nat) : ∀ {L : List ι} {i : ι}, i ∈ L → g i ≤ sumOver L g
  | [], _, h => nomatch h
  | x :: rest, i, h => by
      rw [sumOver_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_add_right _ _
      · have := le_sumOver_of_mem g h'
        omega

theorem sumOver_lt_length_mul {L : List ι} {g : ι → Nat} {B : Nat} (h : ∀ i ∈ L, g i ≤ B)
    {k : ι} (hk : k ∈ L) (hlt : g k < B) : sumOver L g < L.length * B := by
  have hsplit : sumOver L g + sumOver L (fun i => B - g i) = L.length * B := by
    rw [← sumOver_add, ← sumOver_const]
    exact sumOver_congr L (fun i hi => by
      have := h i hi
      omega)
  have hm : B - g k ≤ sumOver L (fun i => B - g i) := le_sumOver_of_mem (fun i => B - g i) hk
  omega

theorem length_pos_of_mem {L : List ι} {i : ι} (h : i ∈ L) : 0 < L.length := by
  cases L with
  | nil => exact nomatch h
  | cons _ _ => exact Nat.succ_pos _

theorem exists_min (f : ι → Nat) : ∀ L : List ι, L ≠ [] → ∃ i0 ∈ L, ∀ i ∈ L, f i0 ≤ f i
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons.mpr (Or.inl rfl), fun i hi => by
      rcases List.mem_cons.mp hi with rfl | h
      · exact Nat.le_refl _
      · exact nomatch h⟩
  | x :: y :: ys, _ => by
      obtain ⟨m, hm, hmin⟩ := exists_min f (y :: ys) (List.cons_ne_nil y ys)
      by_cases hx : f x ≤ f m
      · refine ⟨x, List.mem_cons.mpr (Or.inl rfl), fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | h
        · exact Nat.le_refl _
        · exact Nat.le_trans hx (hmin i h)
      · refine ⟨m, List.mem_cons.mpr (Or.inr hm), fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | h
        · exact Nat.le_of_lt (Nat.lt_of_not_le hx)
        · exact hmin i h

-- A decidable property holds along a whole list, or some member lacks it.
theorem forall_mem_or_exists {α : Type u} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, (∀ a ∈ l, p a) ∨ ∃ a, a ∈ l ∧ ¬p a
  | [] => Or.inl (fun _ h => nomatch h)
  | x :: rest => by
      by_cases hx : p x
      · rcases forall_mem_or_exists p rest with h | ⟨a, ha, h⟩
        · refine Or.inl (fun a ha => ?_)
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hx
          · exact h a ha'
        · exact Or.inr ⟨a, List.mem_cons.mpr (Or.inr ha), h⟩
      · exact Or.inr ⟨x, List.mem_cons.mpr (Or.inl rfl), hx⟩

end Sums

section Indicator

variable {ι : Type u} [DecidableEq ι]

/-- Indicator of coordinate `i` with weight `c`. -/
def indicator (i : ι) (c : Nat) (k : ι) : Nat :=
  if k = i then c else 0

theorem indicator_self (i : ι) (c : Nat) : indicator i c i = c := by
  unfold indicator
  exact if_pos' rfl

theorem indicator_ne {i k : ι} (h : k ≠ i) (c : Nat) : indicator i c k = 0 := by
  unfold indicator
  exact if_neg' h

/-- Summing an indicator over a duplicate-free list containing its support returns the weight. -/
theorem sumOver_indicator :
    ∀ {L : List ι}, L.Nodup → ∀ {i : ι}, i ∈ L → ∀ (c : Nat), sumOver L (indicator i c) = c
  | [], _, _, hMem, _ => nomatch hMem
  | x :: rest, hNodup, i, hMem, c => by
      rw [List.nodup_cons] at hNodup
      rw [sumOver_cons]
      by_cases hx : x = i
      · subst hx
        have hRest : sumOver rest (indicator x c) = sumOver rest (fun _ => 0) :=
          sumOver_congr rest (fun k hk => indicator_ne (fun h : k = x => hNodup.1 (h ▸ hk)) c)
        rw [hRest, sumOver_zero, indicator_self, Nat.add_zero]
      · have hIdxRest : i ∈ rest := by
          rcases List.mem_cons.mp hMem with h | h
          · exact absurd h.symm hx
          · exact h
        rw [indicator_ne hx, sumOver_indicator hNodup.2 hIdxRest c]
        exact Nat.zero_add c

/-- **Local update, one coordinate.** If `g` agrees with `f` except possibly at a listed
    coordinate `v`, then `Σ g + f v = Σ f + g v`. -/
theorem sumOver_update_one {L : List ι} (hL : L.Nodup) {f g : ι → Nat} {v : ι} (hv : v ∈ L)
    (hg : ∀ k, k ≠ v → g k = f k) :
    sumOver L g + f v = sumOver L f + g v := by
  have hPoint : sumOver L (fun k => g k + indicator v (f v) k) =
      sumOver L (fun k => f k + indicator v (g v) k) := by
    apply sumOver_congr
    intro k _
    by_cases hk : k = v
    · rw [hk, indicator_self, indicator_self, Nat.add_comm]
    · rw [hg k hk, indicator_ne hk, indicator_ne hk]
  rw [sumOver_add, sumOver_add, sumOver_indicator hL hv, sumOver_indicator hL hv] at hPoint
  exact hPoint

/-- **Local update, two coordinates.** If `g` agrees with `f` except possibly at distinct
    listed coordinates `u, v`, then `Σ g + (f u + f v) = Σ f + (g u + g v)`. -/
theorem sumOver_update_two {L : List ι} (hL : L.Nodup) {f g : ι → Nat} {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (hg : ∀ k, k ≠ u → k ≠ v → g k = f k) :
    sumOver L g + (f u + f v) = sumOver L f + (g u + g v) := by
  -- Pass through `h`, which agrees with `g` except that `h v = f v`.
  have h1 := sumOver_update_one hL hu (f := f) (g := fun k => if k = v then f v else g k)
    (fun k hk => by
      show (if k = v then f v else g k) = f k
      by_cases hkv : k = v
      · rw [if_pos' hkv, hkv]
      · rw [if_neg' hkv]
        exact hg k hk hkv)
  have h2 := sumOver_update_one hL hv (f := fun k => if k = v then f v else g k) (g := g)
    (fun k hk => by
      show g k = (if k = v then f v else g k)
      rw [if_neg' hk])
  simp only [if_neg' huv, if_pos' trivial] at h1 h2
  omega

end Indicator

section Excess

variable {ι : Type u}

/-- `2a·Σf ≤ Σf² + n·a²`, summing `2a·f i ≤ (f i)² + a²`. -/
theorem two_mul_sumOver_le (f : ι → Nat) (a : Nat) :
    ∀ L : List ι, 2 * (a * sumOver L f) ≤ sqSumOver L f + L.length * (a * a)
  | [] => by
      show 2 * (a * 0) ≤ 0 + 0 * (a * a)
      omega
  | y :: L => by
      rw [sumOver_cons, sqSumOver_cons, List.length_cons]
      have ih := two_mul_sumOver_le f a L
      have hp := two_mul_le_sq_add_sq a (f y)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

-- The case of equality in `two_mul_sumOver_le`: every listed amount is `a`.
theorem eq_of_le_two_mul_sumOver (f : ι → Nat) (a : Nat) : ∀ L : List ι,
    sqSumOver L f + L.length * (a * a) ≤ 2 * (a * sumOver L f) → ∀ i ∈ L, f i = a
  | [], _, _, hi => nomatch hi
  | y :: L, h, i, hi => by
      have h1 := two_mul_sumOver_le f a L
      have h2 := two_mul_le_sq_add_sq a (f y)
      rw [sumOver_cons, sqSumOver_cons, List.length_cons] at h
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at h
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact eq_of_sq_add_sq_le (by omega)
      · exact eq_of_le_two_mul_sumOver f a L (by omega) i hi'

/-- `(Σ_{i ∈ L} f i)² ≤ |L| · Σ_{i ∈ L} (f i)²`: the Cauchy–Schwarz inequality with one of its two
    sequences constant. -/
theorem sq_sumOver_le (f : ι → Nat) :
    ∀ L : List ι, sumOver L f * sumOver L f ≤ L.length * sqSumOver L f
  | [] => Nat.le_refl _
  | y :: L => by
      rw [sumOver_cons, sqSumOver_cons, List.length_cons]
      have ih := sq_sumOver_le f L
      have hc := two_mul_sumOver_le f (f y) L
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      simp only [Nat.mul_comm (sumOver L f) (f y)]
      omega

/-- The case of equality: `(Σ f)² = |L| · Σ f²` exactly when all listed amounts are equal. -/
theorem sq_sumOver_eq_iff (f : ι → Nat) (L : List ι) :
    sumOver L f * sumOver L f = L.length * sqSumOver L f ↔ ∀ i ∈ L, ∀ j ∈ L, f i = f j := by
  cases L with
  | nil => exact ⟨fun _ i hi => (nomatch hi), fun _ => rfl⟩
  | cons y L =>
      constructor
      · intro h
        have hall : ∀ i ∈ L, f i = f y := by
          apply eq_of_le_two_mul_sumOver f (f y) L
          have hle := sq_sumOver_le f L
          rw [sumOver_cons, sqSumOver_cons, List.length_cons] at h
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at h
          simp only [Nat.mul_comm (sumOver L f) (f y)] at h
          omega
        have hy : ∀ i ∈ y :: L, f i = f y := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi'
          · rfl
          · exact hall i hi'
        exact fun i hi j hj => (hy i hi).trans (hy j hj).symm
      · intro h
        have hy : ∀ i ∈ y :: L, f i = f y := fun i hi => h i hi y (List.mem_cons.mpr (Or.inl rfl))
        have hs : sumOver (y :: L) f = (y :: L).length * f y := by
          rw [← sumOver_const]
          exact sumOver_congr _ hy
        have hq : sqSumOver (y :: L) f = (y :: L).length * (f y * f y) := by
          rw [← sumOver_const]
          exact sumOver_congr _ (fun i hi => by
            show f i * f i = f y * f y
            rw [hy i hi])
        rw [hs, hq, Nat.mul_mul_mul_comm, Nat.mul_assoc]

/-- The quadratic potential never falls below `⌊(Σ f)² / |L|⌋`. -/
theorem sq_sumOver_div_le (f : ι → Nat) (L : List ι) :
    sumOver L f * sumOver L f / L.length ≤ sqSumOver L f :=
  Nat.div_le_of_le_mul (sq_sumOver_le f L)

/-- The excess `Σ f² - ⌊(Σ f)² / |L|⌋`: the variance of the listed amounts times `|L|`, rounded up.
    It is `0` only when they are all equal (`excessPotential_eq_zero_iff`); amounts within one
    unit of each other can have a positive excess. -/
def excessPotential (L : List ι) (f : ι → Nat) : Nat :=
  sqSumOver L f - sumOver L f * sumOver L f / L.length

theorem excessPotential_le (L : List ι) (f : ι → Nat) : excessPotential L f ≤ sqSumOver L f :=
  Nat.sub_le _ _

theorem half_excessPotential_le (L : List ι) (f : ι → Nat) :
    excessPotential L f / 2 ≤ sqSumOver L f / 2 := by
  have := excessPotential_le L f
  omega

/-- The excess is `0` exactly when all listed amounts are equal. -/
theorem excessPotential_eq_zero_iff (L : List ι) (f : ι → Nat) :
    excessPotential L f = 0 ↔ ∀ i ∈ L, ∀ j ∈ L, f i = f j := by
  constructor
  · intro h
    apply (sq_sumOver_eq_iff f L).1
    apply Nat.le_antisymm (sq_sumOver_le f L)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_sub_eq_zero h)) (Nat.mul_div_le _ _)
  · intro h
    have e := (sq_sumOver_eq_iff f L).2 h
    unfold excessPotential
    rw [e]
    rcases Nat.eq_zero_or_pos L.length with h0 | hp
    · have hL : L = [] := List.eq_nil_of_length_eq_zero h0
      rw [hL]
      exact Nat.zero_sub _
    · rw [Nat.mul_div_cancel_left _ hp]
      exact Nat.sub_self _

/-- With the total unchanged, the excess and the quadratic potential change by the same amount. -/
theorem excessPotential_add_sqSumOver {L : List ι} {f g : ι → Nat}
    (hsum : sumOver L g = sumOver L f) :
    excessPotential L g + sqSumOver L f = excessPotential L f + sqSumOver L g := by
  have hg := sq_sumOver_div_le g L
  have hf := sq_sumOver_div_le f L
  unfold excessPotential
  rw [hsum] at hg ⊢
  omega

end Excess

end CosmicCovenant.Abstract
