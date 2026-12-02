import CosmicCovenant.Abstract.Sums

/-!
# Shifts, bounded shifts, and clipped perturbations

* `shift f u v d` moves `d` units from coordinate `u` to coordinate `v`.
* `guardedShift c f u v` moves `min (f u - c) (halfGap (f u) (f v))`: never more than the
  surplus of `u` above the lower bound `c`, never more than half the gap.
* `perturbedShift c e b f u v` follows a guarded shift by lowering `v` by the excess `e - b`
  of a perturbation `e` over a buffer `b`, clipped at `c`.

Each fact about totals is an instance of the local update lemmas in `Sums`.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Shift

variable {ι : Type u} [DecidableEq ι]

/-- Move `d` units from coordinate `u` to coordinate `v` (truncated at `0` on `u`). -/
def shift (f : ι → Nat) (u v : ι) (d : Nat) (k : ι) : Nat :=
  if k = u then f u - d
  else if k = v then f v + d
  else f k

theorem shift_source (f : ι → Nat) (u v : ι) (d : Nat) : shift f u v d u = f u - d := by
  unfold shift
  exact if_pos' rfl

theorem shift_target (f : ι → Nat) {u v : ι} (h : u ≠ v) (d : Nat) :
    shift f u v d v = f v + d := by
  unfold shift
  rw [if_neg' (fun hvu : v = u => h hvu.symm)]
  exact if_pos' rfl

theorem shift_other (f : ι → Nat) (u v : ι) (d : Nat) {k : ι} (hku : k ≠ u) (hkv : k ≠ v) :
    shift f u v d k = f k := by
  unfold shift
  rw [if_neg' hku]
  exact if_neg' hkv

theorem shift_zero (f : ι → Nat) (u v : ι) : shift f u v 0 = f := by
  funext k
  unfold shift
  split
  · rename_i h
    rw [h, Nat.sub_zero]
  · split
    · rename_i h
      rw [h, Nat.add_zero]
    · rfl

/-- A shift between distinct listed coordinates preserves the total. -/
theorem sumOver_shift {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) {d : Nat} (hd : d ≤ f u) :
    sumOver L (shift f u v d) = sumOver L f := by
  have h := sumOver_update_two hL hu hv huv (f := f) (g := shift f u v d)
    (fun k hku hkv => shift_other f u v d hku hkv)
  rw [shift_source, shift_target f huv] at h
  omega

/-- A shift drawn only from the surplus of `u` above `c` keeps every coordinate `≥ c`. -/
theorem shift_lower_bound (f : ι → Nat) (c : Nat) (hf : ∀ i, c ≤ f i)
    (u v : ι) {d : Nat} (hd : d ≤ f u - c) :
    ∀ k, c ≤ shift f u v d k := by
  intro k
  unfold shift
  split
  · have := hf u
    omega
  · split
    · have := hf v
      omega
    · exact hf k

/-- Exact bookkeeping of the quadratic potential under a shift between distinct coordinates. -/
theorem sqSumOver_shift_add {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (d : Nat) :
    sqSumOver L (shift f u v d) + (f u * f u + f v * f v) =
      sqSumOver L f + ((f u - d) * (f u - d) + (f v + d) * (f v + d)) := by
  have h := sumOver_update_two hL hu hv huv (f := fun k => f k * f k)
    (g := fun k => shift f u v d k * shift f u v d k)
    (fun k hku hkv => by
      show shift f u v d k * shift f u v d k = f k * f k
      rw [shift_other f u v d hku hkv])
  simp only [shift_source, shift_target f huv] at h
  exact h

/-- A positive shift with `2d ≤ f u - f v` strictly lowers the quadratic potential. -/
theorem sqSumOver_shift_lt {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) {d : Nat} (hd : 0 < d)
    (hBound : 2 * d ≤ f u - f v) :
    sqSumOver L (shift f u v d) < sqSumOver L f := by
  have hAdd := sqSumOver_shift_add hL f hu hv huv d
  have hPair := sq_shift_lt hd hBound
  omega

/-- A positive admissible shift lowers the quadratic potential by at least `2`. -/
theorem sqSumOver_shift_drop {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) {d : Nat} (hd : 0 < d)
    (hBound : 2 * d ≤ f u - f v) :
    sqSumOver L (shift f u v d) + 2 ≤ sqSumOver L f := by
  have hAdd := sqSumOver_shift_add hL f hu hv huv d
  have hId := sq_shift_identity (f u) (f v) d hBound
  have hdd : 1 ≤ d * d := Nat.mul_pos hd hd
  have hassoc : 2 * d * d = 2 * (d * d) := Nat.mul_assoc 2 d d
  omega

end Shift

/-- Half of the gap `x - y`, or `0` when the gap is below `2`. -/
def halfGap (x y : Nat) : Nat := if y + 2 ≤ x then (x - y) / 2 else 0

theorem two_halfGap_le (x y : Nat) : 2 * halfGap x y ≤ x - y := by
  unfold halfGap
  split <;> omega

theorem halfGap_self (x : Nat) : halfGap x x = 0 := by
  unfold halfGap
  split <;> omega

theorem halfGap_eq_zero_iff (x y : Nat) : halfGap x y = 0 ↔ x ≤ y + 1 := by
  unfold halfGap
  constructor
  · intro h
    split at h <;> omega
  · intro h
    split <;> omega

section Guarded

variable {ι : Type u}

/-- Shift amount: at most the surplus of `u` above `c`, and at most half the gap. -/
def shiftAmount (c : Nat) (f : ι → Nat) (u v : ι) : Nat :=
  min (f u - c) (halfGap (f u) (f v))

theorem shiftAmount_le_surplus (c : Nat) (f : ι → Nat) (u v : ι) :
    shiftAmount c f u v ≤ f u - c :=
  Nat.min_le_left _ _

theorem shiftAmount_le (c : Nat) (f : ι → Nat) (u v : ι) : shiftAmount c f u v ≤ f u :=
  Nat.le_trans (shiftAmount_le_surplus c f u v) (Nat.sub_le _ _)

theorem two_shiftAmount_le_gap (c : Nat) (f : ι → Nat) (u v : ι) :
    2 * shiftAmount c f u v ≤ f u - f v := by
  have h1 := two_halfGap_le (f u) (f v)
  have h2 := Nat.min_le_right (f u - c) (halfGap (f u) (f v))
  unfold shiftAmount
  omega

theorem shiftAmount_self (c : Nat) (f : ι → Nat) (u : ι) : shiftAmount c f u u = 0 := by
  unfold shiftAmount
  rw [halfGap_self]
  exact Nat.min_zero _

/-- When the target respects the lower bound, the surplus cap never binds. -/
theorem shiftAmount_eq_halfGap (c : Nat) (f : ι → Nat) (u v : ι) (hv : c ≤ f v) :
    shiftAmount c f u v = halfGap (f u) (f v) := by
  have := two_halfGap_le (f u) (f v)
  unfold shiftAmount
  omega

theorem shiftAmount_eq_zero_iff (c : Nat) (f : ι → Nat) (u v : ι) (hv : c ≤ f v) :
    shiftAmount c f u v = 0 ↔ f u ≤ f v + 1 := by
  rw [shiftAmount_eq_halfGap c f u v hv, halfGap_eq_zero_iff]

-- With no assumption on the state: nothing moves from `u` to `v` exactly when `u` is at or below
-- the lower bound, or within one unit of `v`.
theorem shiftAmount_eq_zero_iff_stuck_or_close (c : Nat) (f : ι → Nat) (u v : ι) :
    shiftAmount c f u v = 0 ↔ f u ≤ c ∨ f u ≤ f v + 1 := by
  unfold shiftAmount halfGap
  constructor
  · intro h
    by_cases hg : f v + 2 ≤ f u
    · rw [if_pos' hg] at h
      rw [Nat.min_def] at h
      by_cases hm : f u - c ≤ (f u - f v) / 2
      · rw [if_pos' hm] at h; omega
      · rw [if_neg' hm] at h; omega
    · omega
  · intro h
    by_cases hg : f v + 2 ≤ f u
    · rw [if_pos' hg, Nat.min_def]
      by_cases hm : f u - c ≤ (f u - f v) / 2
      · rw [if_pos' hm]; omega
      · rw [if_neg' hm]; omega
    · rw [if_neg' hg]; exact Nat.min_zero _

variable [DecidableEq ι]

/-- The bounded half-gap shift from `u` to `v` above the lower bound `c`. -/
def guardedShift (c : Nat) (f : ι → Nat) (u v : ι) : ι → Nat :=
  shift f u v (shiftAmount c f u v)

theorem guardedShift_self (c : Nat) (f : ι → Nat) (u : ι) : guardedShift c f u u = f := by
  unfold guardedShift
  rw [shiftAmount_self, shift_zero]

theorem guardedShift_source (c : Nat) (f : ι → Nat) (u v : ι) :
    guardedShift c f u v u = f u - shiftAmount c f u v :=
  shift_source f u v _

theorem guardedShift_target (c : Nat) (f : ι → Nat) {u v : ι} (h : u ≠ v) :
    guardedShift c f u v v = f v + shiftAmount c f u v :=
  shift_target f h _

theorem guardedShift_other (c : Nat) (f : ι → Nat) (u v : ι) {k : ι} (hku : k ≠ u)
    (hkv : k ≠ v) : guardedShift c f u v k = f k :=
  shift_other f u v _ hku hkv

theorem sumOver_guardedShift {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (guardedShift c f u v) = sumOver L f := by
  by_cases huv : u = v
  · subst huv
    rw [guardedShift_self]
  · exact sumOver_shift hL f hu hv huv (shiftAmount_le c f u v)

theorem guardedShift_lower_bound (c : Nat) (f : ι → Nat) (hf : ∀ i, c ≤ f i) (u v : ι) :
    ∀ k, c ≤ guardedShift c f u v k :=
  shift_lower_bound f c hf u v (shiftAmount_le_surplus c f u v)

theorem guardedShift_eq_self_iff (c : Nat) (f : ι → Nat) (u v : ι) :
    guardedShift c f u v = f ↔ shiftAmount c f u v = 0 := by
  constructor
  · intro h
    have hu := congrFun h u
    rw [guardedShift_source] at hu
    have h1 := shiftAmount_le c f u v
    omega
  · intro h
    unfold guardedShift
    rw [h, shift_zero]

/-- A bounded shift either lowers the quadratic potential by at least `2` or changes nothing.
    (Constructive: both case splits are on decidable propositions.) -/
theorem guardedShift_drop_or_eq {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (guardedShift c f u v) + 2 ≤ sqSumOver L f ∨ guardedShift c f u v = f := by
  by_cases hPos : 0 < shiftAmount c f u v
  · have huv : u ≠ v := by
      intro h
      subst h
      rw [shiftAmount_self] at hPos
      exact Nat.lt_irrefl 0 hPos
    exact Or.inl (sqSumOver_shift_drop hL f hu hv huv hPos (two_shiftAmount_le_gap c f u v))
  · exact Or.inr ((guardedShift_eq_self_iff c f u v).2 (by omega))

theorem sqSumOver_guardedShift_lt_or_eq {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (guardedShift c f u v) < sqSumOver L f ∨ guardedShift c f u v = f := by
  rcases guardedShift_drop_or_eq hL c f hu hv with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

theorem sqSumOver_guardedShift_le {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (guardedShift c f u v) ≤ sqSumOver L f := by
  rcases guardedShift_drop_or_eq hL c f hu hv with h | h
  · exact Nat.le_trans (Nat.le_add_right _ 2) h
  · exact Nat.le_of_eq (congrArg (sqSumOver L) h)

/-- A positive bounded shift lowers the excess potential by at least `2`. -/
theorem excessPotential_guardedShift_drop {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) (hPos : 0 < shiftAmount c f u v) :
    excessPotential L (guardedShift c f u v) + 2 ≤ excessPotential L f := by
  rcases guardedShift_drop_or_eq hL c f hu hv with h | h
  · exact excessPotential_drop (sumOver_guardedShift hL c f hu hv) h
  · rw [guardedShift_eq_self_iff] at h
    omega

end Guarded

section Perturb

variable {ι : Type u} [DecidableEq ι]

/-- Guarded shift, then lower the target by the excess `e - b` of a perturbation `e` over a
    buffer `b`, clipped at the lower bound `c`. -/
def perturbedShift (c e b : Nat) (f : ι → Nat) (u v : ι) : ι → Nat :=
  fun k => if k = v then max c (guardedShift c f u v v - (e - b)) else guardedShift c f u v k

theorem perturbedShift_target (c e b : Nat) (f : ι → Nat) (u v : ι) :
    perturbedShift c e b f u v v = max c (guardedShift c f u v v - (e - b)) := by
  simp only [perturbedShift]
  exact if_pos' trivial

theorem perturbedShift_other (c e b : Nat) (f : ι → Nat) (u v : ι) {k : ι} (hk : k ≠ v) :
    perturbedShift c e b f u v k = guardedShift c f u v k := by
  simp only [perturbedShift]
  exact if_neg' hk

theorem perturbedShift_lower_bound (c e b : Nat) (f : ι → Nat) (hf : ∀ i, c ≤ f i) (u v : ι) :
    ∀ k, c ≤ perturbedShift c e b f u v k := by
  intro k
  simp only [perturbedShift]
  split
  · exact Nat.le_max_left _ _
  · exact guardedShift_lower_bound c f hf u v k

/-- A perturbation no larger than its buffer has no effect. -/
theorem perturbedShift_eq_of_le (c e b : Nat) (f : ι → Nat) (hf : ∀ i, c ≤ f i) (u v : ι)
    (h : e ≤ b) :
    perturbedShift c e b f u v = guardedShift c f u v := by
  funext k
  simp only [perturbedShift, Nat.sub_eq_zero_of_le h, Nat.sub_zero]
  split
  · rename_i hk
    rw [hk]
    exact Nat.max_eq_right (guardedShift_lower_bound c f hf u v v)
  · rfl

/-- Amount actually removed at the target: the excess `e - b`, clipped at the lower bound. -/
def perturbLoss (c e b : Nat) (f : ι → Nat) (u v : ι) : Nat :=
  min (e - b) (guardedShift c f u v v - c)

theorem perturbLoss_le (c e b : Nat) (f : ι → Nat) (u v : ι) :
    perturbLoss c e b f u v ≤ e - b :=
  Nat.min_le_left _ _

/-- Exact accounting: total after the step plus the removed amount equals the total before. -/
theorem sumOver_perturbedShift {L : List ι} (hL : L.Nodup) (c e b : Nat) (f : ι → Nat)
    (hf : ∀ i, c ≤ f i) {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (perturbedShift c e b f u v) + perturbLoss c e b f u v = sumOver L f := by
  have hg := guardedShift_lower_bound c f hf u v v
  have h := sumOver_update_one hL hv (f := guardedShift c f u v)
    (g := perturbedShift c e b f u v) (fun k hk => perturbedShift_other c e b f u v hk)
  rw [perturbedShift_target, sumOver_guardedShift hL c f hu hv] at h
  unfold perturbLoss
  omega

/-- The total never increases, and falls by at most the excess `e - b`. -/
theorem sumOver_perturbedShift_le (c e b : Nat) (f : ι → Nat) (hf : ∀ i, c ≤ f i)
    {L : List ι} (hL : L.Nodup) {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (perturbedShift c e b f u v) ≤ sumOver L f := by
  have h := sumOver_perturbedShift hL c e b f hf hu hv
  omega

theorem sumOver_le_perturbedShift_add (c e b : Nat) (f : ι → Nat) (hf : ∀ i, c ≤ f i)
    {L : List ι} (hL : L.Nodup) {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L f ≤ sumOver L (perturbedShift c e b f u v) + (e - b) := by
  have h := sumOver_perturbedShift hL c e b f hf hu hv
  have hl := perturbLoss_le c e b f u v
  omega

end Perturb

end CosmicCovenant.Abstract
