import CosmicCovenant.Abstract.Shift

/-!
# One step of exact pairwise averaging

Replacing two values by their exact average `(x + y) / 2`, a rational number. To stay in `ℕ` the
result is recorded at doubled scale: `averageStep f u v` holds `2 · f k` off `{u, v}`, and
`f u + f v` at `u` and at `v` (each the doubled average).

* The total is conserved: at doubled scale it doubles (`sumOver_averageStep`).
* `Σ new² + 2 · |f u - f v|² = 4 · Σ f²`, the parallelogram law: at the original scale the sum of
  squares drops by exactly half the squared gap (`sqSumOver_averageStep`).
* A guarded move is this step rounded to whole units, up for the giver and down for the receiver,
  when the giver holds at least as much as the receiver and the receiver is at or above the floor
  (`guardedShift_eq_rounded_average`). In general the two are different: `averageStep` has neither
  a direction nor a floor.

This file is about a single step. Convergence of repeated exact averaging is not formalized here.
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

variable {ι : Type u} [DecidableEq ι]

/-- Exact averaging of `u` and `v`, recorded at doubled scale. -/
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

/-- Exact averaging conserves the total: at doubled scale the total is twice what it was. -/
theorem sumOver_averageStep {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (averageStep f u v) = 2 * sumOver L f := by
  by_cases huv : u = v
  · rw [(averageStep_eq_double_iff f u v).2 (by rw [huv])]
    exact sumOver_mul_left L 2 f
  · have h := sumOver_update_two hL hu hv huv (f := fun k => 2 * f k) (g := averageStep f u v)
      (fun k hku hkv => averageStep_other f u v hku hkv)
    simp only [averageStep_source, averageStep_target] at h
    rw [sumOver_mul_left] at h
    omega

/-- Exact averaging lowers the sum of squares by exactly half the squared gap; at doubled scale,
    `Σ new² + 2 · gap² = 4 · Σ f²`. -/
theorem sqSumOver_averageStep {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (averageStep f u v) + 2 * (gap (f u) (f v) * gap (f u) (f v)) =
      4 * sqSumOver L f := by
  have hsq : sumOver L (fun k => (2 * f k) * (2 * f k)) = 4 * sqSumOver L f := by
    unfold sqSumOver
    rw [← sumOver_mul_left]
    apply sumOver_congr
    intro k _
    rw [Nat.mul_mul_mul_comm]
  by_cases huv : u = v
  · have hg : gap (f u) (f v) = 0 := by
      rw [huv]
      unfold gap
      omega
    rw [(averageStep_eq_double_iff f u v).2 (by rw [huv]), hg]
    exact hsq
  · have h := sumOver_update_two hL hu hv huv (f := fun k => (2 * f k) * (2 * f k))
      (g := fun k => averageStep f u v k * averageStep f u v k)
      (fun k hku hkv => by
        show averageStep f u v k * averageStep f u v k = (2 * f k) * (2 * f k)
        rw [averageStep_other f u v hku hkv])
    simp only [averageStep_source, averageStep_target] at h
    have hp := parallelogram (f u) (f v)
    unfold sqSumOver at hsq ⊢
    omega

/-- **A guarded move is a rounded average.** If the giver `u` holds at least as much as the receiver
    `v`, and `v` is at or above the floor, the move leaves the exact average of the two, rounded up
    for `u` and down for `v`. -/
theorem guardedShift_eq_rounded_average (c : Nat) (f : ι → Nat) {u v : ι} (huv : u ≠ v)
    (hv : c ≤ f v) (hge : f v ≤ f u) :
    guardedShift c f u v u = (averageStep f u v u + 1) / 2 ∧
      guardedShift c f u v v = averageStep f u v v / 2 := by
  rw [guardedShift_source, guardedShift_target c f huv, averageStep_source, averageStep_target,
    shiftAmount_eq_halfGap c f u v hv, halfGap_eq]
  exact ⟨by omega, by omega⟩

end Averaging

end CosmicCovenant.Abstract
