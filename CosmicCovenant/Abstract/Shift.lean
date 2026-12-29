import CosmicCovenant.Abstract.Sums

/-!
# Shifts, bounded shifts, and clipped perturbations

* `shift f u v d` moves `d` units from coordinate `u` to coordinate `v`, if `u ≠ v` and `d ≤ f u`.
  For `d > f u` it empties `u` and still adds `d` to `v`; for `u = v` it only takes `d` away.
* `guardedShift c f u v` moves `min (f u - c) (halfGap (f u) (f v))`, where subtraction stops at
  `0`: never more than `u` holds above the floor `c`, never more than half the gap.
* `perturbedShift c e b f u v` follows a guarded shift by a loss at the receiver `v`: the excess
  `e - b` of a perturbation `e` over an allowance `b`, but not below `c`. It also lifts a receiver
  who is still below `c` up to `c`, with units taken from nobody.

Moves of this kind are well known. In economics a transfer from a richer to a poorer account that
is smaller than the gap is a Pigou–Dalton transfer (Dalton, Economic Journal 30, 348, 1920,
Section 4). Moving whole units between pairs is studied as discrete load balancing and as quantized
consensus; `Sweep` and `Schedules` name the papers. The ledger of `perturbedShift` is bookkeeping
for the definition made here, and we have not looked for an earlier source.

Each fact about totals is an instance of the local update lemmas in `Sums`.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Shift

variable {ι : Type u} [DecidableEq ι]

/-- Move `d` units from coordinate `u` to coordinate `v` (truncated at `0` on `u`). It is a move
    only if `u ≠ v` and `d ≤ f u`. -/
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

/-- A shift of `d ≤ f u` units between distinct listed coordinates `u ≠ v` preserves the total. -/
theorem sumOver_shift {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) {d : Nat} (hd : d ≤ f u) :
    sumOver L (shift f u v d) = sumOver L f := by
  have h := sumOver_update_two hL hu hv huv (f := f) (g := shift f u v d)
    (fun k hku hkv => shift_other f u v d hku hkv)
  rw [shift_source, shift_target f huv] at h
  omega

-- A move that takes from `u` at most what `u` holds above `c` keeps the floor account by account.
theorem shift_floor (f : ι → Nat) (c : Nat) (u v : ι) {d : Nat} (hd : d ≤ f u - c) (k : ι) :
    min c (f k) ≤ shift f u v d k := by
  unfold shift
  by_cases hku : k = u
  · rw [if_pos' hku, hku]
    omega
  · rw [if_neg' hku]
    by_cases hkv : k = v
    · rw [if_pos' hkv, hkv]
      omega
    · rw [if_neg' hkv]
      exact Nat.min_le_right _ _

theorem shift_lower_bound (f : ι → Nat) (c : Nat) (hf : ∀ i, c ≤ f i)
    (u v : ι) {d : Nat} (hd : d ≤ f u - c) :
    ∀ k, c ≤ shift f u v d k := by
  intro k
  have h1 := shift_floor f c u v hd k
  have h2 := hf k
  omega

/-- The quadratic potential after a shift between distinct coordinates, as an equation. -/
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

theorem sqSumOver_shift_lt {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) {d : Nat} (hd : 0 < d) (hBound : 2 * d ≤ f u - f v) :
    sqSumOver L (shift f u v d) < sqSumOver L f := by
  have huv : u ≠ v := by
    intro h
    subst h
    omega
  have hAdd := sqSumOver_shift_add hL f hu hv huv d
  have hPair := sq_shift_lt hd hBound
  omega

/-- **Pigou–Dalton.** Moving `d` units from `u` to `v`, with `0 < d < f u - f v`, lowers the
    quadratic potential by at least `2`. -/
theorem sqSumOver_shift_drop {L : List ι} (hL : L.Nodup) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) {d : Nat} (hd : 0 < d) (hBound : d < f u - f v) :
    sqSumOver L (shift f u v d) + 2 ≤ sqSumOver L f := by
  have huv : u ≠ v := by
    intro h
    subst h
    omega
  have hAdd := sqSumOver_shift_add hL f hu hv huv d
  have hId := sq_transfer (f u) (f v) d (Nat.le_of_lt hBound)
  have hprod : 1 ≤ d * (f u - f v - d) := Nat.mul_pos hd (by omega)
  have hassoc : 2 * d * (f u - f v - d) = 2 * (d * (f u - f v - d)) := Nat.mul_assoc _ _ _
  omega

end Shift

/-- Half of the gap `x - y`, rounded down, or `0` when the gap is below `2`. In `ℕ` the test makes
    no difference (`halfGap_eq`); it is there for unsigned machine words, where `x - y` could wrap
    around. -/
def halfGap (x y : Nat) : Nat := if y + 2 ≤ x then (x - y) / 2 else 0

theorem halfGap_eq (x y : Nat) : halfGap x y = (x - y) / 2 := by
  unfold halfGap
  split <;> omega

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

/-- The amount a guarded move shifts: at most what `u` holds above `c`, and at most half the gap. -/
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

/-- When the receiver is at or above the floor `c`, the floor plays no part: the amount is half the
    gap. -/
theorem shiftAmount_eq_halfGap (c : Nat) (f : ι → Nat) (u v : ι) (hv : c ≤ f v) :
    shiftAmount c f u v = halfGap (f u) (f v) := by
  have := two_halfGap_le (f u) (f v)
  unfold shiftAmount
  omega

theorem shiftAmount_eq_zero_iff (c : Nat) (f : ι → Nat) (u v : ι) (hv : c ≤ f v) :
    shiftAmount c f u v = 0 ↔ f u ≤ f v + 1 := by
  rw [shiftAmount_eq_halfGap c f u v hv, halfGap_eq_zero_iff]

-- With no assumption on the state: nothing moves from `u` to `v` exactly when `u` is at or below
-- the floor, or holds at most one unit more than `v`.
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

/-- The guarded move from `u` to `v`: half the gap, but never more than `u` holds above the floor
    `c`. -/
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

/-- A guarded move conserves the total, from any state. -/
theorem sumOver_guardedShift {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (guardedShift c f u v) = sumOver L f := by
  by_cases huv : u = v
  · subst huv
    rw [guardedShift_self]
  · exact sumOver_shift hL f hu hv huv (shiftAmount_le c f u v)

/-- **The floor is kept account by account.** After a guarded move, account `k` holds at least
    `min c (f k)`: if it held at least `c`, it still does; if it held less, it has lost nothing.
    Nothing is assumed about the other accounts. -/
theorem guardedShift_floor (c : Nat) (f : ι → Nat) (u v k : ι) :
    min c (f k) ≤ guardedShift c f u v k :=
  shift_floor f c u v (shiftAmount_le_surplus c f u v) k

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

/-- A guarded move lowers the quadratic potential by at least `2` or changes nothing, whatever the
    state. -/
theorem guardedShift_drop_or_eq {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (guardedShift c f u v) + 2 ≤ sqSumOver L f ∨ guardedShift c f u v = f := by
  by_cases hPos : 0 < shiftAmount c f u v
  · have h := two_shiftAmount_le_gap c f u v
    exact Or.inl (sqSumOver_shift_drop hL f hu hv hPos (by omega))
  · exact Or.inr ((guardedShift_eq_self_iff c f u v).2 (by omega))

theorem sqSumOver_guardedShift_le {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (guardedShift c f u v) ≤ sqSumOver L f := by
  rcases guardedShift_drop_or_eq hL c f hu hv with h | h
  · exact Nat.le_trans (Nat.le_add_right _ 2) h
  · exact Nat.le_of_eq (congrArg (sqSumOver L) h)

/-- A guarded move that moves something lowers the excess by at least `2`. -/
theorem excessPotential_guardedShift_drop {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) (hPos : 0 < shiftAmount c f u v) :
    excessPotential L (guardedShift c f u v) + 2 ≤ excessPotential L f := by
  have he := excessPotential_add_sqSumOver (sumOver_guardedShift hL c f hu hv)
  rcases guardedShift_drop_or_eq hL c f hu hv with h | h
  · omega
  · rw [guardedShift_eq_self_iff] at h
    omega

end Guarded

section Perturb

variable {ι : Type u} [DecidableEq ι]

/-- A guarded move from `u` to `v`, then, whether or not anything moved, a loss at the receiver `v`:
    the excess `e - b` of a perturbation `e` over an allowance `b`, but never below the floor `c`.

    The formula ends in `max c (…)`. So **a receiver who is still below `c` after the move is lifted
    to `c` with units taken from nobody**, even when `e = 0`; `sumOver_perturbedShift` counts them.
    The allowance `b` is a number in the rule: no account holds it and it is never used up. -/
def perturbedShift (c e b : Nat) (f : ι → Nat) (u v : ι) : ι → Nat :=
  fun k => if k = v then max c (guardedShift c f u v v - (e - b)) else guardedShift c f u v k

-- Floor 5, two empty accounts, no perturbation: the receiver ends with 5 units that nobody gave.
example : [0, 1].map (perturbedShift 5 0 0 (fun _ => 0) (0 : Nat) 1) = [0, 5] := by decide

theorem perturbedShift_target (c e b : Nat) (f : ι → Nat) (u v : ι) :
    perturbedShift c e b f u v v = max c (guardedShift c f u v v - (e - b)) := by
  simp only [perturbedShift]
  exact if_pos' trivial

theorem perturbedShift_other (c e b : Nat) (f : ι → Nat) (u v : ι) {k : ι} (hk : k ≠ v) :
    perturbedShift c e b f u v k = guardedShift c f u v k := by
  simp only [perturbedShift]
  exact if_neg' hk

/-- A perturbation keeps the floor account by account: afterwards `k` holds at least
    `min c (f k)`. (The receiver ends at or above `c` even if it started below.) -/
theorem perturbedShift_floor (c e b : Nat) (f : ι → Nat) (u v k : ι) :
    min c (f k) ≤ perturbedShift c e b f u v k := by
  by_cases hk : k = v
  · rw [hk, perturbedShift_target]
    omega
  · rw [perturbedShift_other c e b f u v hk]
    exact guardedShift_floor c f u v k

theorem perturbedShift_lower_bound (c e b : Nat) (f : ι → Nat) (hf : ∀ i, c ≤ f i) (u v : ι) :
    ∀ k, c ≤ perturbedShift c e b f u v k := by
  intro k
  have h1 := perturbedShift_floor c e b f u v k
  have h2 := hf k
  omega

/-- If the receiver starts at or above the floor, a perturbation no larger than the allowance costs
    nothing: the result is the guarded move. -/
theorem perturbedShift_eq_of_le (c e b : Nat) (f : ι → Nat) (u v : ι) (hv : c ≤ f v)
    (h : e ≤ b) : perturbedShift c e b f u v = guardedShift c f u v := by
  funext k
  by_cases hk : k = v
  · have hg := guardedShift_floor c f u v v
    rw [hk, perturbedShift_target]
    omega
  · exact perturbedShift_other c e b f u v hk

/-- What the perturbation takes from the receiver: the excess `e - b`, but no more than the
    receiver holds above the floor after the move. -/
def perturbLoss (c e b : Nat) (f : ι → Nat) (u v : ι) : Nat :=
  min (e - b) (guardedShift c f u v v - c)

theorem perturbLoss_le (c e b : Nat) (f : ι → Nat) (u v : ι) :
    perturbLoss c e b f u v ≤ e - b :=
  Nat.min_le_left _ _

/-- **Ledger of a perturbed move**, for every state: `total after + taken = total before + created`.
    `perturbLoss` is what the perturbation took. The last term is what the receiver still lacked
    after the move and was given from nowhere; it is `0` if the receiver started at or above the
    floor. -/
theorem sumOver_perturbedShift {L : List ι} (hL : L.Nodup) (c e b : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (perturbedShift c e b f u v) + perturbLoss c e b f u v =
      sumOver L f + (c - guardedShift c f u v v) := by
  have h := sumOver_update_one hL hv (f := guardedShift c f u v)
    (g := perturbedShift c e b f u v) (fun k hk => perturbedShift_other c e b f u v hk)
  rw [perturbedShift_target, sumOver_guardedShift hL c f hu hv] at h
  unfold perturbLoss
  omega

/-- If the receiver starts at or above the floor, a perturbed move does not raise the total. -/
theorem sumOver_perturbedShift_le (c e b : Nat) (f : ι → Nat) {L : List ι} (hL : L.Nodup)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) (hcv : c ≤ f v) :
    sumOver L (perturbedShift c e b f u v) ≤ sumOver L f := by
  have h := sumOver_perturbedShift hL c e b f hu hv
  have hg := guardedShift_floor c f u v v
  omega

/-- A perturbed move lowers the total by at most the excess `e - b`. -/
theorem sumOver_le_perturbedShift_add (c e b : Nat) (f : ι → Nat) {L : List ι} (hL : L.Nodup)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L f ≤ sumOver L (perturbedShift c e b f u v) + (e - b) := by
  have h := sumOver_perturbedShift hL c e b f hu hv
  have hl := perturbLoss_le c e b f u v
  omega

end Perturb

end CosmicCovenant.Abstract
