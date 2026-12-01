import CosmicCovenant.Algebra
import CosmicCovenant.Abstract.Quadratic

/-!
# Finite sums over a duplicate-free list

`sumOver L f = Σ_{i ∈ L} f i` and the quadratic potential `sqSumOver L f = Σ_{i ∈ L} (f i)²`.

The workhorse is the **local update lemma** (`sumOver_update_one`, `sumOver_update_two`):
if `g` agrees with `f` outside one or two listed coordinates, the two sums differ only by
the values at those coordinates. Conservation, potential bookkeeping and perturbation
accounting are all instances. Also here: Cauchy–Schwarz in `ℕ`, and the excess of the
quadratic potential over its balanced level `(Σ f)² / |L|`.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Sums

variable {ι : Type u}

/-- `Σ_{i ∈ L} f i`. -/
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

/-- Pointwise `≤` lifts to sums. -/
theorem sumOver_le (L : List ι) {f g : ι → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    sumOver L f ≤ sumOver L g :=
  foldSum_pointwise_le L f g h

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

section CauchySchwarz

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

/-- **Cauchy–Schwarz:** `(Σ_{i ∈ L} f i)² ≤ |L| · Σ_{i ∈ L} (f i)²`. -/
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

/-- The quadratic potential never falls below `(Σ f)² / |L|`. -/
theorem sq_sumOver_div_le (f : ι → Nat) (L : List ι) :
    sumOver L f * sumOver L f / L.length ≤ sqSumOver L f :=
  Nat.div_le_of_le_mul (sq_sumOver_le f L)

/-- Excess of the quadratic potential over its balanced level `(Σ f)² / |L|`. -/
def excessPotential (L : List ι) (f : ι → Nat) : Nat :=
  sqSumOver L f - sumOver L f * sumOver L f / L.length

theorem excessPotential_le (L : List ι) (f : ι → Nat) : excessPotential L f ≤ sqSumOver L f :=
  Nat.sub_le _ _

/-- With the total unchanged, a drop of the potential is a drop of the excess. -/
theorem excessPotential_drop {L : List ι} {f g : ι → Nat} (hsum : sumOver L g = sumOver L f)
    (h : sqSumOver L g + 2 ≤ sqSumOver L f) :
    excessPotential L g + 2 ≤ excessPotential L f := by
  have hM := sq_sumOver_div_le g L
  unfold excessPotential
  rw [hsum] at hM ⊢
  omega

end CauchySchwarz

end CosmicCovenant.Abstract
