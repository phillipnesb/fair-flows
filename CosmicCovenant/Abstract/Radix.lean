/-!
# The cheapest base

Count the cost of `d` digits in base `b` as `b · d`: each digit has to tell `b` symbols apart. If
there are more than 65,536 different numbers to write, no base costs less than base 3
(`base_three_is_cheapest`), and 65,536 is the last exception: base 2 writes that many at cost 32,
and base 3 needs 33 (`last_exception`). For some smaller sizes base 2, 4 or 5 is cheaper than 3.

**The proof in short.** `b ^ 3 ≤ 3 ^ b` for every `b`, so three more digits never cost more in
base 3. For each base from 2 to 5 it is then enough to check three lengths in a row; for `b ≥ 6`
already `b ≤ 3 ^ ⌊b / 3⌋`.

**Credits.** The most economical radix (often called radix economy) is discussed in High-Speed
Computing Devices (Engineering Research Associates, 1950, Section 6-7). Hayes ("Third Base",
American Scientist 89(6), 490, 2001, Figure 2) states, without proof, that base 3 is best for all
but finitely many sizes. The measure does not describe the cost of circuits: see Etiemble (2019,
arXiv:1908.06841).
-/

namespace CosmicCovenant.Abstract

theorem cube_step (x : Nat) (hx : 3 ≤ x) : (x + 1) ^ 3 ≤ 3 * x ^ 3 := by
  have e : ∀ y : Nat, y ^ 3 = y * y * y := fun y => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h2 : 3 * x ≤ x * x := Nat.mul_le_mul_right x hx
  have h3 : 3 * (x * x) ≤ x * x * x := by
    rw [Nat.mul_comm (x * x) x]; exact Nat.mul_le_mul_right (x * x) hx
  have s : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
  have t : (x * x + 2 * x + 1) * (x + 1) = x * x * x + 3 * (x * x) + 3 * x + 1 := by
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 x x, Nat.one_mul]; omega
  rw [e, e, s, t]; omega

/-- `b ^ 3 ≤ 3 ^ b` for every natural number `b`. -/
theorem cube_le_three_pow : ∀ b : Nat, b ^ 3 ≤ 3 ^ b
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n+4 => Nat.le_trans (cube_step (n+3) (by omega)) (by
      rw [Nat.pow_succ 3 (n+3), Nat.mul_comm (3 ^ (n+3)) 3]
      exact Nat.mul_le_mul_left 3 (cube_le_three_pow (n+3)))

theorem radix_by_threes (b n : Nat) (h0 : b ^ n ≤ 3 ^ (b * n / 3))
    (h1 : b ^ (n + 1) ≤ 3 ^ (b * (n + 1) / 3))
    (h2 : b ^ (n + 2) ≤ 3 ^ (b * (n + 2) / 3)) : ∀ k, b ^ (n + k) ≤ 3 ^ (b * (n + k) / 3)
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | k + 3 => by
    have ih := radix_by_threes b n h0 h1 h2 k
    have e : b * (n + (k + 3)) / 3 = b * (n + k) / 3 + b := by
      have : b * (n + (k + 3)) = b * (n + k) + 3 * b := by
        rw [← Nat.add_assoc, Nat.mul_add b (n + k) 3, Nat.mul_comm b 3]
      rw [this]; omega
    rw [e, ← Nat.add_assoc, Nat.pow_add b (n + k) 3, Nat.pow_add 3 _ b]
    exact Nat.mul_le_mul ih (cube_le_three_pow b)

theorem two_pow_le_three_pow (d : Nat) (h : 17 ≤ d) : 2 ^ d ≤ 3 ^ (2 * d / 3) := by
  have := radix_by_threes 2 17 (by decide) (by decide) (by decide) (d - 17)
  rw [Nat.add_sub_cancel' h] at this; exact this

theorem lt_of_radix_pow_lt (b d n : Nat) (h : b ^ n < b ^ d) (hb : 0 < b) : n < d :=
  Nat.lt_of_not_le (fun g => absurd h (Nat.not_lt_of_le (Nat.pow_le_pow_right hb g)))

theorem le_three_pow_div : ∀ b, 6 ≤ b → b ≤ 3 ^ (b / 3)
  | 6, _ => by decide
  | 7, _ => by decide
  | 8, _ => by decide
  | b + 9, _ => by
    have ih := le_three_pow_div (b + 6) (by omega)
    have e : (b + 9) / 3 = (b + 6) / 3 + 1 := by omega
    rw [e, Nat.pow_succ]; omega
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, h => absurd h (by decide)
  | 3, h => absurd h (by decide)
  | 4, h => absurd h (by decide)
  | 5, h => absurd h (by decide)

theorem no_base_is_cheaper (b d : Nat) (h : 65536 < b ^ d) : b ^ d ≤ 3 ^ (b * d / 3) := by
  match b, h with
  | 0, h =>
    cases d with
    | zero => exact absurd h (by decide)
    | succ d => rw [Nat.pow_succ, Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero _)
  | 1, h => rw [Nat.one_pow] at h; exact absurd h (by decide)
  | 2, h => exact two_pow_le_three_pow d (lt_of_radix_pow_lt 2 d 16 h (by decide))
  | 3, _ => rw [Nat.mul_div_cancel_left d (by decide : 0 < 3)]; exact Nat.le_refl _
  | 4, h =>
    have e : (4 : Nat) ^ d = 2 ^ (2 * d) := by rw [Nat.pow_mul]
    have g : 4 * d = 2 * (2 * d) := by omega
    rw [e] at h ⊢
    rw [g]; exact two_pow_le_three_pow (2 * d) (lt_of_radix_pow_lt 2 (2 * d) 16 h (by decide))
  | 5, h =>
    have g : 1 < d := lt_of_radix_pow_lt 5 d 1 (Nat.lt_trans (by decide) h) (by decide)
    have := radix_by_threes 5 2 (by decide) (by decide) (by decide) (d - 2)
    rw [Nat.add_sub_cancel' g] at this; exact this
  | b + 6, _ =>
    refine Nat.le_trans (Nat.pow_le_pow_left (le_three_pow_div (b + 6) (Nat.le_add_left 6 b)) d) ?_
    rw [← Nat.pow_mul]
    refine Nat.pow_le_pow_right (by decide) ?_
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_right_comm]
    exact Nat.mul_le_mul_right d (Nat.div_mul_le_self (b + 6) 3)

/-- **Above 65,536 no base is cheaper than base 3.** If more than 65,536 different numbers can be
    written with `d` digits in base `b`, then base 3 can write as many at cost at most `b · d`. Another
    base may cost the same: `2 ^ 27` numbers cost 54 in base 2 and in base 3. -/
theorem base_three_is_cheapest (M b d : Nat) (hM : 65536 < M) (h : M ≤ b ^ d) :
    ∃ t, M ≤ 3 ^ t ∧ 3 * t ≤ b * d :=
  ⟨b * d / 3, Nat.le_trans h (no_base_is_cheaper b d (Nat.lt_of_lt_of_le hM h)),
    Nat.mul_div_le (b * d) 3⟩

example : 2 ^ 27 ≤ 3 ^ 18 ∧ ¬2 ^ 27 ≤ 3 ^ 17 ∧ 2 * 27 = 3 * 18 := by decide

/-- **65,536 is an exception**, the last by `base_three_is_cheapest`: base 2 writes that many
    different numbers at cost 32, and base 3 costs more. -/
theorem last_exception : 65536 ≤ 2 ^ 16 ∧ ∀ t, 65536 ≤ 3 ^ t → 2 * 16 < 3 * t := by
  refine ⟨by decide, fun t h => ?_⟩
  have : 10 < t := Nat.lt_of_not_le (fun g =>
    absurd (Nat.le_trans h (Nat.pow_le_pow_right (by decide) g)) (by decide))
  omega

end CosmicCovenant.Abstract
