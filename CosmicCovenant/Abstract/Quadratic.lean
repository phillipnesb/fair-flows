/-!
# Quadratic identities in ℕ

Facts about squares of natural numbers, used by every potential argument: the exact drop of
`x² + y²` when units move from `x` to `y`; `2ay ≤ a² + y²` with its case of equality; and the
bracket inequality `(2q+1)·x ≤ x² + q(q+1)`, with equality at `x = q` and at `x = q + 1`.
-/

universe u

namespace CosmicCovenant.Abstract

/-- **One transfer.** Moving `d` units from `x` to `y`, for any `d ≤ x - y`, lowers `x² + y²` by
    exactly `2d(x - y - d)`. -/
theorem sq_transfer (x y d : Nat) (h : d ≤ x - y) :
    (x - d) * (x - d) + (y + d) * (y + d) + 2 * d * (x - y - d) = x * x + y * y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_mul]
  · -- `0 < d` forces `y + d ≤ x`; write `x = y + d + r` and compare monomials.
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show y + d ≤ x by omega)
    have h1 : y + d + r - d = y + r := by omega
    have h2 : y + d + r - y - d = r := by omega
    rw [h1, h2]
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm d y, Nat.mul_comm r y, Nat.mul_comm r d]
    omega

/-- The same drop for a move of at most half the gap, `2d ≤ x - y`, written as
    `2d(x - y - 2d) + 2d²`: it is at least `2d²`. -/
theorem sq_shift_identity (x y d : Nat) (h : 2 * d ≤ x - y) :
    (x - d) * (x - d) + (y + d) * (y + d) + 2 * d * ((x - y) - 2 * d) + 2 * d * d =
      x * x + y * y := by
  have e := sq_transfer x y d (by omega)
  have s : 2 * d * (x - y - d) = 2 * d * (x - y - 2 * d) + 2 * d * d := by
    rw [← Nat.mul_add]
    exact congrArg (2 * d * ·) (by omega)
  rw [s, ← Nat.add_assoc] at e
  exact e

theorem sq_shift_lt {x y d : Nat} (hd : 0 < d) (h : 2 * d ≤ x - y) :
    (x - d) * (x - d) + (y + d) * (y + d) < x * x + y * y := by
  have e := sq_shift_identity x y d h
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

-- The case of equality: `y² + a² ≤ 2ay` forces `y = a`.
theorem eq_of_sq_add_sq_le {a y : Nat} (h : y * y + a * a ≤ 2 * (a * y)) : y = a := by
  rcases Nat.lt_or_ge a y with hlt | hge
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exfalso
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
    simp only [Nat.mul_comm t a] at h
    omega
  · rcases Nat.lt_or_ge y a with hlt | hge'
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      exfalso
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
      simp only [Nat.mul_comm t y] at h
      omega
    · exact Nat.le_antisymm hge hge'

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
