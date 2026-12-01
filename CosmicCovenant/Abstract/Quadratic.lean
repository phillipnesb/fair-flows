/-!
# Quadratic identities in ℕ

Pointwise facts about squares of natural numbers used by every potential argument:
the exact drop of `x² + y²` under a shift, `2ay ≤ a² + y²`, and the bracket inequality
`(2q+1)·x ≤ x² + q(q+1)`, which is an equality exactly at `x ∈ {q, q+1}`.
-/

universe u

namespace CosmicCovenant.Abstract

/-- Moving `d` units from `x` to `y` (with `2d ≤ x - y`) lowers `x² + y²` by exactly
    `2d(x - y - 2d) + 2d²`. -/
theorem sq_shift_identity (x y d : Nat) (h : 2 * d ≤ x - y) :
    (x - d) * (x - d) + (y + d) * (y + d) + 2 * d * ((x - y) - 2 * d) + 2 * d * d =
      x * x + y * y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_mul]
  · -- `0 < d` forces `y + 2d ≤ x`; write `x = y + 2d + r` and compare monomials.
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show y + 2 * d ≤ x by omega)
    have h1 : y + 2 * d + r - d = y + d + r := by omega
    have h2 : y + 2 * d + r - y - 2 * d = r := by omega
    rw [h1, h2]
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm d y, Nat.mul_comm r y, Nat.mul_comm r d]
    omega

/-- A positive shift with `2d ≤ x - y` strictly lowers `x² + y²`. -/
theorem sq_shift_lt {x y d : Nat} (hd : 0 < d) (h : 2 * d ≤ x - y) :
    (x - d) * (x - d) + (y + d) * (y + d) < x * x + y * y := by
  have hExact := sq_shift_identity x y d h
  have hPos : 0 < 2 * d * d := Nat.mul_pos (Nat.mul_pos (by decide) hd) hd
  omega

/-- `2ay ≤ y² + a²` in `ℕ`. -/
theorem two_mul_le_sq_add_sq (a y : Nat) : 2 * (a * y) ≤ y * y + a * a := by
  rcases Nat.le_total a y with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm t a]
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm t y]
    omega

/-- Bracket inequality: `(2q+1)·x ≤ x² + q(q+1)` for all naturals `q, x`. -/
theorem bracket_le (q x : Nat) : (2 * q + 1) * x ≤ x * x + q * (q + 1) := by
  rcases Nat.lt_or_ge x (q + 1) with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show x ≤ q by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.one_mul, Nat.mul_one]
    simp only [Nat.mul_comm t x]
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.one_mul, Nat.mul_one]
    simp only [Nat.mul_comm t q]
    omega

/-- The bracket inequality is an equality at `x = q` and at `x = q + 1`. -/
theorem bracket_eq (q x : Nat) (h : x = q ∨ x = q + 1) :
    (2 * q + 1) * x = x * x + q * (q + 1) := by
  rcases h with rfl | rfl
  · simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.one_mul, Nat.mul_one]
    omega
  · simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.one_mul, Nat.mul_one]
    omega

end CosmicCovenant.Abstract
