import CosmicCovenant.Abstract.Shift

/-!
# Exact pairwise averaging (rational dynamics in integer coordinates)

Replacing two values by their exact average `(x + y) / 2` is the rational-valued version of
the dynamics. To stay in `ℕ` it is recorded at doubled resolution: `averageStep f u v` holds
`2 · f k` off `{u, v}` and `f u + f v` at `u` and `v` (each the doubled average).

* The total doubles exactly: the mean is conserved exactly.
* `Σ new² + 2 · gap(f u, f v)² = 4 · Σ f²` (parallelogram law): at the original resolution the
  potential drops by exactly half the squared gap.
* A step changes nothing (beyond the rescaling) exactly when `f u = f v`.

Asymptotic convergence of repeated exact averaging to the mean needs limits and is not
formalized here (core Lean 4.14 has no rational or real numbers).
-/

universe u

namespace CosmicCovenant.Abstract

/-- Natural absolute difference `|x − y|`. -/
def gap (x y : Nat) : Nat := (x - y) + (y - x)

/-- Parallelogram law in `ℕ`: `2(x + y)² + 2|x − y|² = (2x)² + (2y)²`. -/
theorem parallelogram (x y : Nat) :
    (x + y) * (x + y) + (x + y) * (x + y) + 2 * (gap x y * gap x y) =
      (2 * x) * (2 * x) + (2 * y) * (2 * y) := by
  unfold gap
  rcases Nat.le_total x y with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : x - (x + t) = 0 := by omega
    have h2 : x + t - x = t := by omega
    rw [h1, h2]
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.zero_add]
    simp only [Nat.mul_comm t x]
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : y + t - y = t := by omega
    have h2 : y - (y + t) = 0 := by omega
    rw [h1, h2]
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.add_zero]
    simp only [Nat.mul_comm t y]
    omega

section Averaging

variable {ι : Type u}

theorem sumOver_mul_left (L : List ι) (a : Nat) (f : ι → Nat) :
    sumOver L (fun k => a * f k) = a * sumOver L f := by
  induction L with
  | nil => exact (Nat.mul_zero a).symm
  | cons x rest ih => rw [sumOver_cons, sumOver_cons, ih, Nat.mul_add]

variable [DecidableEq ι]

/-- Exact averaging of `u` and `v`, recorded at doubled resolution. -/
def averageStep (f : ι → Nat) (u v : ι) (k : ι) : Nat :=
  if k = u ∨ k = v then f u + f v else 2 * f k

theorem averageStep_source (f : ι → Nat) (u v : ι) : averageStep f u v u = f u + f v := by
  unfold averageStep
  exact if_pos' (Or.inl rfl)

theorem averageStep_target (f : ι → Nat) (u v : ι) : averageStep f u v v = f u + f v := by
  unfold averageStep
  exact if_pos' (Or.inr rfl)

theorem averageStep_other (f : ι → Nat) (u v : ι) {k : ι} (hku : k ≠ u) (hkv : k ≠ v) :
    averageStep f u v k = 2 * f k := by
  unfold averageStep
  exact if_neg' (fun h => h.elim hku hkv)

/-- Exact averaging conserves the mean: the total at doubled resolution is twice the total. -/
theorem sumOver_averageStep {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    sumOver L (averageStep f u v) = 2 * sumOver L f := by
  have h := sumOver_update_two hL hu hv huv (f := fun k => 2 * f k) (g := averageStep f u v)
    (fun k hku hkv => averageStep_other f u v hku hkv)
  simp only [averageStep_source, averageStep_target] at h
  rw [sumOver_mul_left] at h
  omega

/-- Exact averaging lowers the potential by exactly half the squared gap:
    `Σ new² + 2 · gap² = 4 · Σ f²`. -/
theorem sqSumOver_averageStep {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    sqSumOver L (averageStep f u v) + 2 * (gap (f u) (f v) * gap (f u) (f v)) =
      4 * sqSumOver L f := by
  have h := sumOver_update_two hL hu hv huv (f := fun k => (2 * f k) * (2 * f k))
    (g := fun k => averageStep f u v k * averageStep f u v k)
    (fun k hku hkv => by
      show averageStep f u v k * averageStep f u v k = (2 * f k) * (2 * f k)
      rw [averageStep_other f u v hku hkv])
  simp only [averageStep_source, averageStep_target] at h
  have hsq : sumOver L (fun k => (2 * f k) * (2 * f k)) = 4 * sqSumOver L f := by
    unfold sqSumOver
    rw [← sumOver_mul_left]
    apply sumOver_congr
    intro k _
    rw [Nat.mul_mul_mul_comm]
  have hp := parallelogram (f u) (f v)
  unfold sqSumOver at hsq ⊢
  omega

/-- An averaging step changes nothing beyond the rescaling exactly when the two values agree. -/
theorem averageStep_eq_double_iff (f : ι → Nat) (u v : ι) :
    averageStep f u v = (fun k => 2 * f k) ↔ f u = f v := by
  constructor
  · intro h
    have hu := congrFun h u
    rw [averageStep_source] at hu
    omega
  · intro h
    funext k
    unfold averageStep
    split
    · rename_i hk
      rcases hk with rfl | rfl <;> omega
    · rfl

end Averaging

end CosmicCovenant.Abstract
