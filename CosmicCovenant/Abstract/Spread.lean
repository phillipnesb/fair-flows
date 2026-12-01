import CosmicCovenant.Abstract.Sweep

/-!
# Spread at equilibrium along two-way links

A `Walk pairs i k n` is an `n`-step walk from `i` to `k` along links present in `pairs` in both
orientations. In a balanced state (`f u ≤ f v + 1` on every pair), the values at the ends of
such a walk differ by at most `n`; so iterated sweeps over a schedule whose two-way walks have
length at most `D` reach a state with spread at most `D`.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Spread

variable {ι : Type u}

/-- `Walk pairs i k n`: an `n`-step walk from `i` to `k` using only links present in `pairs` in
    both orientations. -/
inductive Walk (pairs : List (ι × ι)) : ι → ι → Nat → Prop
  | refl (i : ι) : Walk pairs i i 0
  | step {i j k : ι} {n : Nat} :
      (i, j) ∈ pairs → (j, i) ∈ pairs → Walk pairs j k n → Walk pairs i k (n + 1)

/-- If every scheduled pair satisfies `f u ≤ f v + 1`, values at the two ends of an `n`-step
    walk differ by at most `n`. -/
theorem Walk.spread {pairs : List (ι × ι)} {f : ι → Nat}
    (hb : ∀ e ∈ pairs, f e.1 ≤ f e.2 + 1) {i k : ι} {n : Nat} (w : Walk pairs i k n) :
    f i ≤ f k + n ∧ f k ≤ f i + n := by
  induction w with
  | refl _ => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | @step i j k n hij hji _ ih =>
      have h1 : f i ≤ f j + 1 := hb _ hij
      have h2 : f j ≤ f i + 1 := hb _ hji
      exact ⟨by omega, by omega⟩

/-- If any two listed indices are joined by a walk of length at most `D`, a balanced state has
    spread at most `D`. -/
theorem spread_le_of_walks {pairs : List (ι × ι)} {f : ι → Nat}
    (hb : ∀ e ∈ pairs, f e.1 ≤ f e.2 + 1) (L : List ι) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) :
    ∀ i ∈ L, ∀ k ∈ L, f i ≤ f k + D := by
  intro i hi k hk
  obtain ⟨n, hn, w⟩ := hconn i hi k hk
  have := (w.spread hb).1
  omega

variable [DecidableEq ι]

/-- If any two listed indices are joined by a two-way walk of length `≤ D`, iterated sweeps
    reach, within `Σ (f i)² / 2` repetitions, a state whose values on `L` differ by at most
    `D`. -/
theorem sweep_reaches_spread_le {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) (hf : ∀ i, c ≤ f i) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) :
    ∃ k, k ≤ sqSumOver L f / 2 ∧
      ∀ i ∈ L, ∀ j ∈ L, iter (sweep c pairs) k f i ≤ iter (sweep c pairs) k f j + D := by
  obtain ⟨k, hk, hbal⟩ := sweep_reaches_balanced hL c pairs hS f hf
  exact ⟨k, hk, spread_le_of_walks hbal L D hconn⟩

end Spread

end CosmicCovenant.Abstract
