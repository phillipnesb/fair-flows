import CosmicCovenant.Abstract.Shift

/-!
# Truncated residues

Arithmetic facts showing that, when every input lies below a modulus `M`, the capped shift
used by fixed-width implementations coincides with the unbounded one, the updated value stays
below `M`, and the pair total is preserved.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

/-- The headroom cap `M - 1 - y` never binds when `x < M`. -/
theorem cap_inactive {x y c M : Nat} (hx : x < M) :
    min (min (x - c) (halfGap x y)) (M - 1 - y) = min (x - c) (halfGap x y) := by
  unfold halfGap
  split <;> omega

/-- The updated target value stays below the modulus. -/
theorem shifted_target_lt {x y c p M : Nat} (hx : x < M) (hy : y < M) (hc : c < M) :
    max c (y + min (x - c) (halfGap x y) - p) < M := by
  unfold halfGap
  split <;> omega

/-- With the target above the lower bound and the perturbation absorbed, the two updated
    values have the same total as before. -/
theorem pair_total_preserved (x y c e b : Nat) (hy : c ≤ y) (heb : e ≤ b) :
    (x - min (x - c) (halfGap x y)) + max c (y + min (x - c) (halfGap x y) - (e - b)) =
      x + y := by
  unfold halfGap
  split <;> omega

end CosmicCovenant.Abstract
