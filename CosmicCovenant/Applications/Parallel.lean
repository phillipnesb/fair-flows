import CosmicCovenant.Abstract.Sweep

/-!
# Parallel moves (Part VII)

Guarded moves on disjoint pairs commute. So two transfers that touch four different holders may
happen at the same time, or be observed in either order, with the same result: the earlier
theorems, proved for one move at a time, extend to simultaneous moves on disjoint pairs.
-/

namespace CosmicCovenant.Parallel

open CosmicCovenant CosmicCovenant.Abstract

universe u

variable {ι : Type u}

/-- The amount moved depends only on the two holders involved. -/
theorem shiftAmount_congr (c : Nat) {f g : ι → Nat} {u v : ι} (hu : g u = f u) (hv : g v = f v) :
    shiftAmount c g u v = shiftAmount c f u v := by
  unfold shiftAmount
  rw [hu, hv]

variable [DecidableEq ι]

/-- **Disjoint moves commute**: if the pairs `(u, v)` and `(a, b)` share no holder, the two
    guarded moves give the same state in either order. -/
theorem guardedShift_comm (c : Nat) (f : ι → Nat) {u v a b : ι}
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    guardedShift c (guardedShift c f u v) a b = guardedShift c (guardedShift c f a b) u v := by
  by_cases huv : u = v
  · subst huv
    rw [guardedShift_self, guardedShift_self]
  by_cases hab : a = b
  · subst hab
    rw [guardedShift_self, guardedShift_self]
  have sab : shiftAmount c (guardedShift c f u v) a b = shiftAmount c f a b :=
    shiftAmount_congr c (guardedShift_other c f u v (Ne.symm hua) (Ne.symm hva))
      (guardedShift_other c f u v (Ne.symm hub) (Ne.symm hvb))
  have suv : shiftAmount c (guardedShift c f a b) u v = shiftAmount c f u v :=
    shiftAmount_congr c (guardedShift_other c f a b hua hub) (guardedShift_other c f a b hva hvb)
  funext k
  by_cases hku : k = u
  · subst hku
    rw [guardedShift_other c _ a b hua hub, guardedShift_source, guardedShift_source, suv,
      guardedShift_other c f a b hua hub]
  by_cases hkv : k = v
  · subst hkv
    rw [guardedShift_other c _ a b hva hvb, guardedShift_target c f huv,
      guardedShift_target c _ huv, suv, guardedShift_other c f a b hva hvb]
  by_cases hka : k = a
  · subst hka
    rw [guardedShift_source, sab, guardedShift_other c f u v hku hkv,
      guardedShift_other c _ u v hku hkv, guardedShift_source]
  by_cases hkb : k = b
  · subst hkb
    rw [guardedShift_target c _ hab, sab, guardedShift_other c f u v hku hkv,
      guardedShift_other c _ u v hku hkv, guardedShift_target c f hab]
  · rw [guardedShift_other c _ a b hka hkb, guardedShift_other c f u v hku hkv,
      guardedShift_other c _ u v hku hkv, guardedShift_other c f a b hka hkb]

/-- **Adjacent disjoint steps of a schedule may be swapped** without changing the outcome. -/
theorem sweep_swap (c : Nat) {u v a b : ι} (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a)
    (hvb : v ≠ b) (rest : List (ι × ι)) (f : ι → Nat) :
    sweep c ((u, v) :: (a, b) :: rest) f = sweep c ((a, b) :: (u, v) :: rest) f := by
  show sweep c rest (guardedShift c (guardedShift c f u v) a b) =
    sweep c rest (guardedShift c (guardedShift c f a b) u v)
  rw [guardedShift_comm c f hua hub hva hvb]

/-- Example: on `(40, 12, 20, 2)` the moves `0 → 1` and `2 → 3` give `(26, 26, 11, 11)` in
    either order. -/
theorem ex_parallel :
    [0, 1, 2, 3].map (sweep 0 [((0 : Nat), 1), (2, 3)]
      (fun i => if i = 0 then 40 else if i = 1 then 12 else if i = 2 then 20 else 2)) =
        [26, 26, 11, 11] ∧
    [0, 1, 2, 3].map (sweep 0 [((2 : Nat), 3), (0, 1)]
      (fun i => if i = 0 then 40 else if i = 1 then 12 else if i = 2 then 20 else 2)) =
        [26, 26, 11, 11] := by decide

end CosmicCovenant.Parallel
