import CosmicCovenant.Abstract.Shift

/-!
# Arithmetic for fixed-width implementations

Three facts about the formulas that fixed-width code computes for one move from `x` to `y`.

* If every input lies below a modulus `M`, the headroom cap never binds (`cap_inactive`) and the
  new value of the receiver stays below `M` (`shifted_target_lt`).
* For numbers of any size, giver and receiver together keep their total if the receiver is at or
  above the floor and the perturbation is within its allowance (`pair_total_preserved`). A
  receiver who is still below the floor after the move is lifted to it by the final `max c`,
  which adds to the total.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

/-- The headroom cap `M - 1 - y` never binds when `x < M`. -/
theorem cap_inactive {x y c M : Nat} (hx : x < M) :
    min (min (x - c) (halfGap x y)) (M - 1 - y) = min (x - c) (halfGap x y) := by
  unfold halfGap
  split <;> omega

/-- If `x`, `y` and `c` are below the modulus, so is the new value of the receiver. -/
theorem shifted_target_lt {x y c p M : Nat} (hx : x < M) (hy : y < M) (hc : c < M) :
    max c (y + min (x - c) (halfGap x y) - p) < M := by
  unfold halfGap
  split <;> omega

/-- If the receiver is at or above the floor (`c ≤ y`) and the perturbation is within its allowance
    (`e ≤ b`), the two new values have the same total as before. -/
theorem pair_total_preserved (x y c e b : Nat) (hy : c ≤ y) (heb : e ≤ b) :
    (x - min (x - c) (halfGap x y)) + max c (y + min (x - c) (halfGap x y) - (e - b)) =
      x + y := by
  unfold halfGap
  split <;> omega

end CosmicCovenant.Abstract
