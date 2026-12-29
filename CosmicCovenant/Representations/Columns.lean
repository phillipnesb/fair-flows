import CosmicCovenant.Algebra
import CosmicCovenant.Abstract.Shift
import CosmicCovenant.Representations.Numerals

/-!
# Column arithmetic

Addition, truncated subtraction, comparison, halving, the half gap and the transfer
`min (x ∸ c) (halfGap x y)`, worked out digit by digit. In base 10 the steps are the ones taught at
school. Each method is proved correct in every base at once, so base 2 is not a separate case.

* `addColumns`: column addition with carries, `Z + bⁿ·carry = c + X + Y`.
* `subColumns`: column subtraction with borrows, `Z + Y + br = X + bⁿ·borrow`. The borrow out of
  the last column is `1` exactly when `X < Y`, and the `n` digits written denote
  `(bⁿ − Y + X) mod bⁿ`: ten's complement in base 10, two's complement in base 2.
* `shortDiv`: short division, most significant digit first, `Q·m + r = N`. In base 2, halving moves
  every bit one place right (`shortDiv_binary`).
* `add`, `tsub`, `lt`, `halve`, `minNum`, `halfGap`, `transfer`: the same on numerals as written,
  most significant digit first. The result is a digit string with the right value, not always the
  shortest one: zero may come out as `[]` or `[0, 0]`, and leading zeros are kept.
* In base 2 the columns of addition are a chain of full adders and those of subtraction a chain of
  full subtractors (`addColumns_two`, `subColumns_two`), with `fullAdder` and `fullSubtractor` given
  as Boolean formulas.

Internally columns are processed least significant first (`valueLE`); `ofDigits` reads the
written order, and `ofDigits_eq_valueLE_reverse` connects the two.
-/

namespace CosmicCovenant.Columns

open CosmicCovenant.Numerals

/-! ## Column order -/

/-- Value of a digit string read least significant digit first. -/
def valueLE (b : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + b * valueLE b ds

/-- All digits are below the base. -/
def Valid (b : Nat) (ds : List Nat) : Prop := ∀ d ∈ ds, d < b

/-- Peel off the units column: `value = first digit + b · value of the rest`. -/
theorem valueLE_headD_tail (b : Nat) : ∀ ds : List Nat,
    valueLE b ds = ds.headD 0 + b * valueLE b ds.tail
  | [] => by show 0 = 0 + b * 0; rw [Nat.mul_zero]
  | _ :: _ => rfl

/-- A new most significant column adds `bⁿ · d`. -/
theorem valueLE_append_digit (b : Nat) : ∀ (ds : List Nat) (d : Nat),
    valueLE b (ds ++ [d]) = valueLE b ds + b ^ ds.length * d
  | [], d => by
      show d + b * 0 = 0 + b ^ 0 * d
      rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
      omega
  | e :: ds, d => by
      show e + b * valueLE b (ds ++ [d]) = (e + b * valueLE b ds) + b ^ (ds.length + 1) * d
      rw [valueLE_append_digit b ds d, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (b ^ ds.length) b,
        Nat.mul_assoc]
      omega

/-- The written (most significant first) value is the column value of the reversed string. -/
theorem ofDigits_eq_valueLE_reverse (b : Nat) : ∀ ds : List Nat,
    ofDigits b ds = valueLE b ds.reverse
  | [] => rfl
  | d :: ds => by
      rw [ofDigits_cons, List.reverse_cons, valueLE_append_digit, List.length_reverse,
        ← ofDigits_eq_valueLE_reverse b ds, Nat.mul_comm (b ^ ds.length) d]
      omega

/-- Column value is the written value of the reversed string. -/
theorem valueLE_eq_ofDigits_reverse (b : Nat) (ds : List Nat) :
    valueLE b ds = ofDigits b ds.reverse := by
  rw [ofDigits_eq_valueLE_reverse, List.reverse_reverse]

/-- An `n`-column numeral with valid digits is below `bⁿ`. -/
theorem valueLE_lt {b : Nat} {ds : List Nat} (h : Valid b ds) : valueLE b ds < b ^ ds.length := by
  have := ofDigits_lt b ds.reverse (fun d hd => h d (List.mem_reverse.mp hd))
  rwa [List.length_reverse, ← valueLE_eq_ofDigits_reverse] at this

theorem valid_reverse {b : Nat} {ds : List Nat} (h : Valid b ds) : Valid b ds.reverse :=
  fun d hd => h d (List.mem_reverse.mp hd)

theorem headD_lt {b : Nat} (hb : 0 < b) : ∀ {xs : List Nat}, Valid b xs → xs.headD 0 < b
  | [], _ => hb
  | x :: _, h => h x (List.mem_cons.mpr (Or.inl rfl))

theorem valid_tail {b : Nat} : ∀ {xs : List Nat}, Valid b xs → Valid b xs.tail
  | [], _ => fun _ hd => nomatch hd
  | _ :: _, h => fun d hd => h d (List.mem_cons.mpr (Or.inr hd))

theorem length_tail_le {xs : List Nat} {n : Nat} (h : xs.length ≤ n + 1) : xs.tail.length ≤ n := by
  cases xs with
  | nil => exact Nat.zero_le n
  | cons _ t => exact Nat.le_of_succ_le_succ h

theorem eq_nil_of_length_le_zero {xs : List Nat} (h : xs.length ≤ 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ t => exact absurd h (Nat.not_succ_le_zero t.length)

theorem scale {A B k C D : Nat} (b : Nat) (h : A + B + k = C + D) :
    b * A + b * B + b * k = b * C + b * D := by
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, h]

theorem scale' {A B C D E : Nat} (b : Nat) (h : A + B = C + D + E) :
    b * A + b * B = b * C + b * D + b * E := by
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, h]

/-! ## Addition with carries -/

/-- `n` columns of addition with incoming carry `c`; returns the digits and the carry-out. -/
def addColumns (b : Nat) : Nat → Nat → List Nat → List Nat → List Nat × Nat
  | 0, c, _, _ => ([], c)
  | n + 1, c, xs, ys =>
      let s := xs.headD 0 + ys.headD 0 + c
      let r := addColumns b n (s / b) xs.tail ys.tail
      (s % b :: r.1, r.2)

/-- Addition over `n` columns writes `n` digits (plus the carry-out). -/
theorem addColumns_length (b : Nat) : ∀ (n c : Nat) (xs ys : List Nat),
    (addColumns b n c xs ys).1.length = n
  | 0, _, _, _ => rfl
  | n + 1, c, xs, ys => by
      show (addColumns b n _ xs.tail ys.tail).1.length + 1 = n + 1
      rw [addColumns_length b n]

/-- **Column addition**: `Z + bⁿ·carry = c + X + Y`. -/
theorem addColumns_spec (b : Nat) : ∀ (n c : Nat) (xs ys : List Nat),
    xs.length ≤ n → ys.length ≤ n →
      valueLE b (addColumns b n c xs ys).1 + b ^ n * (addColumns b n c xs ys).2 =
        c + valueLE b xs + valueLE b ys
  | 0, c, xs, ys, hx, hy => by
      rw [eq_nil_of_length_le_zero hx, eq_nil_of_length_le_zero hy]
      show 0 + 1 * c = c + 0 + 0
      omega
  | n + 1, c, xs, ys, hx, hy => by
      have ih := addColumns_spec b n ((xs.headD 0 + ys.headD 0 + c) / b) xs.tail ys.tail
        (length_tail_le hx) (length_tail_le hy)
      have h2 := scale' b ih
      have hdm := Nat.mod_add_div (xs.headD 0 + ys.headD 0 + c) b
      show (xs.headD 0 + ys.headD 0 + c) % b +
          b * valueLE b (addColumns b n ((xs.headD 0 + ys.headD 0 + c) / b) xs.tail ys.tail).1 +
          b ^ (n + 1) * (addColumns b n ((xs.headD 0 + ys.headD 0 + c) / b) xs.tail ys.tail).2 = _
      rw [valueLE_headD_tail b xs, valueLE_headD_tail b ys, Nat.pow_succ,
        Nat.mul_comm (b ^ n) b, Nat.mul_assoc]
      omega

/-- With valid digits and a carry of at most `1`, every carry stays at most `1`. -/
theorem addColumns_carry_le (b : Nat) (hb : 0 < b) : ∀ (n c : Nat) (xs ys : List Nat),
    c ≤ 1 → Valid b xs → Valid b ys → (addColumns b n c xs ys).2 ≤ 1
  | 0, _, _, _, hc, _, _ => hc
  | n + 1, c, xs, ys, hc, hx, hy => by
      have h1 := headD_lt hb hx
      have h2 := headD_lt hb hy
      have hcar : (xs.headD 0 + ys.headD 0 + c) / b ≤ 1 :=
        Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr (by omega))
      exact addColumns_carry_le b hb n _ xs.tail ys.tail hcar (valid_tail hx) (valid_tail hy)

/-- Every digit written by column addition is a valid digit. -/
theorem addColumns_valid (b : Nat) (hb : 0 < b) : ∀ (n c : Nat) (xs ys : List Nat),
    Valid b (addColumns b n c xs ys).1
  | 0, _, _, _ => fun _ hd => nomatch hd
  | n + 1, c, xs, ys => fun d hd => by
      rcases List.mem_cons.mp hd with h | h
      · rw [h]; exact Nat.mod_lt _ hb
      · exact addColumns_valid b hb n _ xs.tail ys.tail d h

/-! ## Subtraction with borrows -/

/-- `n` columns of subtraction with incoming borrow `br`; returns digits and borrow-out. -/
def subColumns (b : Nat) : Nat → Nat → List Nat → List Nat → List Nat × Nat
  | 0, br, _, _ => ([], br)
  | n + 1, br, xs, ys =>
      if ys.headD 0 + br ≤ xs.headD 0 then
        let r := subColumns b n 0 xs.tail ys.tail
        ((xs.headD 0 - ys.headD 0 - br) :: r.1, r.2)
      else
        let r := subColumns b n 1 xs.tail ys.tail
        ((xs.headD 0 + b - ys.headD 0 - br) :: r.1, r.2)

/-- Subtraction over `n` columns writes `n` digits. -/
theorem subColumns_length (b : Nat) : ∀ (n br : Nat) (xs ys : List Nat),
    (subColumns b n br xs ys).1.length = n
  | 0, _, _, _ => rfl
  | n + 1, br, xs, ys => by
      unfold subColumns
      split
      · show (subColumns b n 0 xs.tail ys.tail).1.length + 1 = n + 1
        rw [subColumns_length b n]
      · show (subColumns b n 1 xs.tail ys.tail).1.length + 1 = n + 1
        rw [subColumns_length b n]

/-- The borrow is always `0` or `1`. -/
theorem subColumns_borrow_le (b : Nat) : ∀ (n br : Nat) (xs ys : List Nat),
    br ≤ 1 → (subColumns b n br xs ys).2 ≤ 1
  | 0, _, _, _, h => h
  | n + 1, br, xs, ys, _ => by
      unfold subColumns
      split
      · exact subColumns_borrow_le b n 0 xs.tail ys.tail (by decide)
      · exact subColumns_borrow_le b n 1 xs.tail ys.tail (by decide)

/-- **Column subtraction**: `Z + Y + br = X + bⁿ·borrow`. -/
theorem subColumns_spec (b : Nat) (hb : 0 < b) : ∀ (n br : Nat) (xs ys : List Nat),
    xs.length ≤ n → ys.length ≤ n → Valid b ys → br ≤ 1 →
      valueLE b (subColumns b n br xs ys).1 + valueLE b ys + br =
        valueLE b xs + b ^ n * (subColumns b n br xs ys).2
  | 0, br, xs, ys, hx, hy, _, _ => by
      rw [eq_nil_of_length_le_zero hx, eq_nil_of_length_le_zero hy]
      show 0 + 0 + br = 0 + 1 * br
      omega
  | n + 1, br, xs, ys, hx, hy, hv, hbr => by
      have hyb := headD_lt hb hv
      rw [valueLE_headD_tail b xs, valueLE_headD_tail b ys, Nat.pow_succ, Nat.mul_comm (b ^ n) b,
        Nat.mul_assoc]
      unfold subColumns
      split
      · rename_i hc
        have ih := subColumns_spec b hb n 0 xs.tail ys.tail (length_tail_le hx) (length_tail_le hy)
          (valid_tail hv) (by decide)
        have h2 := scale b ih
        show (xs.headD 0 - ys.headD 0 - br) + b * valueLE b (subColumns b n 0 xs.tail ys.tail).1 +
          (ys.headD 0 + b * valueLE b ys.tail) + br =
          xs.headD 0 + b * valueLE b xs.tail + b * (b ^ n * (subColumns b n 0 xs.tail ys.tail).2)
        rw [Nat.mul_zero] at h2
        omega
      · rename_i hc
        have ih := subColumns_spec b hb n 1 xs.tail ys.tail (length_tail_le hx) (length_tail_le hy)
          (valid_tail hv) (by decide)
        have h2 := scale b ih
        show (xs.headD 0 + b - ys.headD 0 - br) + b * valueLE b (subColumns b n 1 xs.tail ys.tail).1 +
          (ys.headD 0 + b * valueLE b ys.tail) + br =
          xs.headD 0 + b * valueLE b xs.tail + b * (b ^ n * (subColumns b n 1 xs.tail ys.tail).2)
        rw [Nat.mul_one] at h2
        omega

/-- Every digit written by column subtraction is a valid digit. -/
theorem subColumns_valid (b : Nat) (hb : 0 < b) : ∀ (n br : Nat) (xs ys : List Nat),
    Valid b xs → Valid b (subColumns b n br xs ys).1
  | 0, _, _, _, _ => fun _ hd => nomatch hd
  | n + 1, br, xs, ys, hx => by
      have hxb := headD_lt hb hx
      unfold subColumns
      split
      · intro d hd
        rcases List.mem_cons.mp hd with h | h
        · rw [h]; omega
        · exact subColumns_valid b hb n 0 xs.tail ys.tail (valid_tail hx) d h
      · rename_i hc
        intro d hd
        rcases List.mem_cons.mp hd with h | h
        · rw [h]; omega
        · exact subColumns_valid b hb n 1 xs.tail ys.tail (valid_tail hx) d h

theorem zero_or_one {x : Nat} (h : x ≤ 1) : x = 0 ∨ x = 1 :=
  match x, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl

section Compare

variable {b n : Nat} {xs ys : List Nat}

/-- **The borrow flag is the comparison**: the borrow-out is `1` exactly when `X < Y`. -/
theorem subColumns_borrow_iff (hb : 0 < b) (hx : xs.length ≤ n) (hy : ys.length ≤ n)
    (vx : Valid b xs) (vy : Valid b ys) :
    (subColumns b n 0 xs ys).2 = 1 ↔ valueLE b xs < valueLE b ys := by
  have hs := subColumns_spec b hb n 0 xs ys hx hy vy (by decide)
  have hz := valueLE_lt (subColumns_valid b hb n 0 xs ys vx)
  rw [subColumns_length] at hz
  have hX : valueLE b xs < b ^ n :=
    Nat.lt_of_lt_of_le (valueLE_lt vx) (Nat.pow_le_pow_right hb hx)
  have hbo := subColumns_borrow_le b n 0 xs ys (by decide)
  rcases zero_or_one hbo with h | h
  · rw [h, Nat.mul_zero] at hs
    rw [h]
    exact ⟨fun h01 => absurd h01 (by decide), fun hlt => by omega⟩
  · rw [h, Nat.mul_one] at hs
    rw [h]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- **Wrap-around difference**: `n` columns of subtraction write the digits of
    `(bⁿ − Y + X) mod bⁿ`, the ten's complement in base 10 and the two's complement in base 2. -/
theorem subColumns_wrap (hb : 0 < b) (hx : xs.length ≤ n) (hy : ys.length ≤ n)
    (vx : Valid b xs) (vy : Valid b ys) :
    valueLE b (subColumns b n 0 xs ys).1 = (b ^ n - valueLE b ys + valueLE b xs) % b ^ n := by
  have hs := subColumns_spec b hb n 0 xs ys hx hy vy (by decide)
  have hz := valueLE_lt (subColumns_valid b hb n 0 xs ys vx)
  rw [subColumns_length] at hz
  have hY : valueLE b ys < b ^ n :=
    Nat.lt_of_lt_of_le (valueLE_lt vy) (Nat.pow_le_pow_right hb hy)
  have hbo := subColumns_borrow_le b n 0 xs ys (by decide)
  rcases zero_or_one hbo with h | h
  · rw [h, Nat.mul_zero] at hs
    have e : b ^ n - valueLE b ys + valueLE b xs =
        valueLE b (subColumns b n 0 xs ys).1 + b ^ n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  · rw [h, Nat.mul_one] at hs
    have e : b ^ n - valueLE b ys + valueLE b xs = valueLE b (subColumns b n 0 xs ys).1 := by
      omega
    rw [e, Nat.mod_eq_of_lt hz]

/-- Without a borrow-out, the columns hold the true difference `X − Y`. -/
theorem subColumns_eq_sub (hb : 0 < b) (hx : xs.length ≤ n) (hy : ys.length ≤ n)
    (vx : Valid b xs) (vy : Valid b ys) (hle : valueLE b ys ≤ valueLE b xs) :
    valueLE b (subColumns b n 0 xs ys).1 = valueLE b xs - valueLE b ys := by
  have hs := subColumns_spec b hb n 0 xs ys hx hy vy (by decide)
  have hn : (subColumns b n 0 xs ys).2 ≠ 1 := fun h =>
    absurd ((subColumns_borrow_iff hb hx hy vx vy).mp h) (Nat.not_lt.mpr hle)
  have h0 : (subColumns b n 0 xs ys).2 = 0 := by
    have := subColumns_borrow_le b n 0 xs ys (by decide)
    omega
  rw [h0, Nat.mul_zero] at hs
  omega

end Compare

/-! ## Short division (most significant digit first) -/

/-- Short division of a digit string by `m`, carrying remainder `r` from the left; returns
    the quotient digits and the final remainder. -/
def shortDiv (b m : Nat) : Nat → List Nat → List Nat × Nat
  | r, [] => ([], r)
  | r, d :: ds =>
      let p := shortDiv b m ((r * b + d) % m) ds
      ((r * b + d) / m :: p.1, p.2)

/-- Short division writes one quotient digit per dividend digit. -/
theorem shortDiv_length (b m : Nat) : ∀ (r : Nat) (ds : List Nat),
    (shortDiv b m r ds).1.length = ds.length
  | _, [] => rfl
  | r, d :: ds => by
      show (shortDiv b m ((r * b + d) % m) ds).1.length + 1 = ds.length + 1
      rw [shortDiv_length b m]

/-- **Short division**: `Q·m + rem = r·b^len + N`. -/
theorem shortDiv_spec (b m : Nat) : ∀ (r : Nat) (ds : List Nat),
    ofDigits b (shortDiv b m r ds).1 * m + (shortDiv b m r ds).2 = r * b ^ ds.length + ofDigits b ds
  | r, [] => by
      show 0 * m + r = r * 1 + 0
      rw [Nat.zero_mul, Nat.mul_one]
      omega
  | r, d :: ds => by
      have ih := shortDiv_spec b m ((r * b + d) % m) ds
      show ofDigits b ((r * b + d) / m :: (shortDiv b m ((r * b + d) % m) ds).1) * m +
          (shortDiv b m ((r * b + d) % m) ds).2 = r * b ^ (ds.length + 1) + ofDigits b (d :: ds)
      rw [ofDigits_cons, ofDigits_cons, shortDiv_length] at *
      have e1 : ((r * b + d) / m * b ^ ds.length +
          ofDigits b (shortDiv b m ((r * b + d) % m) ds).1) * m =
          ((r * b + d) / m * m) * b ^ ds.length +
            ofDigits b (shortDiv b m ((r * b + d) % m) ds).1 * m := by
        rw [Nat.add_mul, Nat.mul_right_comm]
      have e2 : (r * b + d) / m * m + (r * b + d) % m = r * b + d := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (r * b + d) m
      have e3 : ((r * b + d) / m * m) * b ^ ds.length + (r * b + d) % m * b ^ ds.length =
          r * (b ^ ds.length * b) + d * b ^ ds.length := by
        rw [← Nat.add_mul, e2, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b (b ^ ds.length)]
      rw [e1, Nat.pow_succ]
      omega

/-- The running remainder of short division stays below the divisor. -/
theorem shortDiv_rem_lt (b m : Nat) (hm : 0 < m) : ∀ (r : Nat) (ds : List Nat),
    r < m → (shortDiv b m r ds).2 < m
  | _, [], h => h
  | _, _ :: ds, _ => shortDiv_rem_lt b m hm _ ds (Nat.mod_lt _ hm)

/-- Short division writes valid quotient digits. -/
theorem shortDiv_valid (b m : Nat) (hm : 0 < m) : ∀ (r : Nat) (ds : List Nat),
    r < m → Valid b ds → Valid b (shortDiv b m r ds).1
  | _, [], _, _ => fun _ hd => nomatch hd
  | r, d :: ds, hr, hv => by
      have hd : d < b := hv d (List.mem_cons.mpr (Or.inl rfl))
      have hrb : r * b + b ≤ m * b := by
        have := Nat.mul_le_mul_right b (show r + 1 ≤ m by omega)
        rwa [Nat.add_mul, Nat.one_mul] at this
      intro e he
      rcases List.mem_cons.mp he with h | h
      · rw [h]
        apply (Nat.div_lt_iff_lt_mul hm).mpr
        rw [Nat.mul_comm b m]
        omega
      · exact shortDiv_valid b m hm _ ds (Nat.mod_lt _ hm)
          (fun x hx => hv x (List.mem_cons.mpr (Or.inr hx))) e h

/-- Shift a digit string one place right: `r` enters on the left, the last digit falls out. -/
def shiftIn : Nat → List Nat → List Nat
  | _, [] => []
  | r, d :: ds => r :: shiftIn d ds

/-- The last digit of `ds`, or `r` if `ds` is empty. -/
def lastOr : List Nat → Nat → Nat
  | [], r => r
  | d :: ds, _ => lastOr ds d

/-- **Halving in binary is a right shift**: the quotient is the bit string shifted one place
    right (the incoming remainder entering on the left) and the remainder is the bit that falls
    out. -/
theorem shortDiv_binary : ∀ (r : Nat) (ds : List Nat), Valid 2 ds →
    shortDiv 2 2 r ds = (shiftIn r ds, lastOr ds r)
  | _, [], _ => rfl
  | r, d :: ds, hv => by
      have hd : d < 2 := hv d (List.mem_cons.mpr (Or.inl rfl))
      have e1 : (r * 2 + d) / 2 = r := by omega
      have e2 : (r * 2 + d) % 2 = d := by omega
      show (((r * 2 + d) / 2) :: (shortDiv 2 2 ((r * 2 + d) % 2) ds).1,
          (shortDiv 2 2 ((r * 2 + d) % 2) ds).2) = (r :: shiftIn d ds, lastOr ds d)
      rw [e1, e2, shortDiv_binary d ds (fun x hx => hv x (List.mem_cons.mpr (Or.inr hx)))]

/-! ## Numerals as written -/

/-- Column addition of written numerals (a final carry of `0` is not written). -/
def add (b : Nat) (xs ys : List Nat) : List Nat :=
  let r := addColumns b (max xs.length ys.length) 0 xs.reverse ys.reverse
  if r.2 = 0 then r.1.reverse else (r.1 ++ [r.2]).reverse

/-- Truncated subtraction `X ∸ Y` of written numerals: subtract by columns; a borrow-out
    means `X < Y`, and the answer is `0`, written `[]`. -/
def tsub (b : Nat) (xs ys : List Nat) : List Nat :=
  let r := subColumns b (max xs.length ys.length) 0 xs.reverse ys.reverse
  if r.2 = 0 then r.1.reverse else []

/-- Comparison `X < Y` of written numerals, read off the borrow flag. -/
def lt (b : Nat) (xs ys : List Nat) : Bool :=
  decide ((subColumns b (max xs.length ys.length) 0 xs.reverse ys.reverse).2 = 1)

/-- Halving a written numeral by short division by `2`. -/
def halve (b : Nat) (xs : List Nat) : List Nat := (shortDiv b 2 0 xs).1

/-- The smaller of two written numerals. -/
def minNum (b : Nat) (xs ys : List Nat) : List Nat := if lt b ys xs then ys else xs

/-- The half gap by hand: subtract, then halve. -/
def halfGap (b : Nat) (xs ys : List Nat) : List Nat := halve b (tsub b xs ys)

/-- The transfer `min (X ∸ C) (halfGap X Y)` by hand: two subtractions, one halving, one
    comparison. -/
def transfer (b : Nat) (xs ys cs : List Nat) : List Nat :=
  minNum b (tsub b xs cs) (halfGap b xs ys)

section Written

variable {b : Nat} {xs ys : List Nat}

private theorem lens (xs ys : List Nat) :
    xs.reverse.length ≤ max xs.length ys.length ∧ ys.reverse.length ≤ max xs.length ys.length := by
  rw [List.length_reverse, List.length_reverse]
  exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- **Addition as written**: column addition computes `X + Y`. -/
theorem ofDigits_add (xs ys : List Nat) : ofDigits b (add b xs ys) = ofDigits b xs + ofDigits b ys := by
  have hs := addColumns_spec b (max xs.length ys.length) 0 xs.reverse ys.reverse
    (lens xs ys).1 (lens xs ys).2
  rw [ofDigits_eq_valueLE_reverse b xs, ofDigits_eq_valueLE_reverse b ys]
  unfold add
  dsimp only
  split
  · rename_i h0
    rw [h0, Nat.mul_zero] at hs
    rw [ofDigits_eq_valueLE_reverse, List.reverse_reverse]
    omega
  · rw [ofDigits_eq_valueLE_reverse, List.reverse_reverse, valueLE_append_digit, addColumns_length]
    omega

/-- Column addition of valid numerals is a valid numeral. -/
theorem add_valid (hb : 2 ≤ b) (vx : Valid b xs) (vy : Valid b ys) : Valid b (add b xs ys) := by
  have hb0 : 0 < b := Nat.lt_of_lt_of_le (by decide) hb
  have hc := addColumns_carry_le b hb0 (max xs.length ys.length) 0 xs.reverse ys.reverse
    (by decide) (valid_reverse vx) (valid_reverse vy)
  unfold add
  dsimp only
  split
  · exact fun d hd => addColumns_valid b hb0 _ _ _ _ d (List.mem_reverse.mp hd)
  · intro d hd
    rcases List.mem_append.mp (List.mem_reverse.mp hd) with h | h
    · exact addColumns_valid b hb0 _ _ _ _ d h
    · rw [List.mem_singleton.mp h]
      exact Nat.lt_of_le_of_lt hc hb

/-- **Comparison as written**: the borrow test decides `X < Y`. -/
theorem lt_iff (hb : 0 < b) (vx : Valid b xs) (vy : Valid b ys) :
    lt b xs ys = true ↔ ofDigits b xs < ofDigits b ys := by
  rw [ofDigits_eq_valueLE_reverse, ofDigits_eq_valueLE_reverse]
  have h := subColumns_borrow_iff hb (lens xs ys).1 (lens xs ys).2 (valid_reverse vx)
    (valid_reverse vy)
  exact ⟨fun hl => h.mp (of_decide_eq_true hl), fun hl => decide_eq_true (h.mpr hl)⟩

/-- **Truncated subtraction as written**: `X ∸ Y`. -/
theorem ofDigits_tsub (hb : 0 < b) (vx : Valid b xs) (vy : Valid b ys) :
    ofDigits b (tsub b xs ys) = ofDigits b xs - ofDigits b ys := by
  have hbo := subColumns_borrow_le b (max xs.length ys.length) 0 xs.reverse ys.reverse (by decide)
  have hiff := subColumns_borrow_iff hb (lens xs ys).1 (lens xs ys).2 (valid_reverse vx)
    (valid_reverse vy)
  rw [ofDigits_eq_valueLE_reverse b xs, ofDigits_eq_valueLE_reverse b ys]
  unfold tsub
  dsimp only
  split
  · rename_i h0
    have hle : valueLE b ys.reverse ≤ valueLE b xs.reverse := Nat.not_lt.mp fun hlt => by
      have := hiff.mpr hlt
      omega
    rw [ofDigits_eq_valueLE_reverse, List.reverse_reverse]
    exact subColumns_eq_sub hb (lens xs ys).1 (lens xs ys).2 (valid_reverse vx) (valid_reverse vy) hle
  · rename_i h0
    have hlt := hiff.mp (by omega)
    show 0 = _
    omega

/-- Truncated subtraction of valid numerals is a valid numeral. -/
theorem tsub_valid (hb : 0 < b) (vx : Valid b xs) : Valid b (tsub b xs ys) := by
  unfold tsub
  dsimp only
  split
  · exact fun d hd => subColumns_valid b hb _ 0 _ _ (valid_reverse vx) d (List.mem_reverse.mp hd)
  · exact fun _ hd => nomatch hd

/-- **Halving as written**: short division by `2` computes `⌊X / 2⌋`. -/
theorem ofDigits_halve (xs : List Nat) : ofDigits b (halve b xs) = ofDigits b xs / 2 := by
  have hs := shortDiv_spec b 2 0 xs
  have hr := shortDiv_rem_lt b 2 (by decide) 0 xs (by decide)
  rw [Nat.zero_mul, Nat.zero_add] at hs
  unfold halve
  omega

/-- Halving a valid numeral gives a valid numeral. -/
theorem halve_valid (vx : Valid b xs) : Valid b (halve b xs) :=
  shortDiv_valid b 2 (by decide) 0 xs (by decide) vx

/-- **Minimum as written**: compare, keep the smaller. -/
theorem ofDigits_minNum (hb : 0 < b) (vx : Valid b xs) (vy : Valid b ys) :
    ofDigits b (minNum b xs ys) = min (ofDigits b xs) (ofDigits b ys) := by
  have h := lt_iff hb vy vx
  unfold minNum
  split
  · rename_i hc
    have := h.mp hc
    omega
  · rename_i hc
    have : ¬ofDigits b ys < ofDigits b xs := fun hlt => hc (h.mpr hlt)
    omega

/-- The minimum of valid numerals is a valid numeral. -/
theorem minNum_valid (vx : Valid b xs) (vy : Valid b ys) : Valid b (minNum b xs ys) := by
  unfold minNum
  split
  · exact vy
  · exact vx

/-- **The half gap by hand** has the value of `Abstract.halfGap`, in every base. -/
theorem ofDigits_halfGap (hb : 0 < b) (vx : Valid b xs) (vy : Valid b ys) :
    ofDigits b (halfGap b xs ys) = Abstract.halfGap (ofDigits b xs) (ofDigits b ys) := by
  unfold halfGap
  rw [ofDigits_halve, ofDigits_tsub hb vx vy, Abstract.halfGap_eq]

/-- The half gap by hand writes a valid numeral. -/
theorem halfGap_valid (hb : 0 < b) (vx : Valid b xs) : Valid b (halfGap b xs ys) :=
  halve_valid (tsub_valid hb vx)

/-- **The transfer by hand** has the value `min (X ∸ C) (halfGap X Y)`, in every base. -/
theorem ofDigits_transfer (hb : 0 < b) {cs : List Nat} (vx : Valid b xs) (vy : Valid b ys)
    (vc : Valid b cs) :
    ofDigits b (transfer b xs ys cs) =
      min (ofDigits b xs - ofDigits b cs) (Abstract.halfGap (ofDigits b xs) (ofDigits b ys)) := by
  unfold transfer
  rw [ofDigits_minNum hb (tsub_valid hb vx) (halfGap_valid hb vx), ofDigits_tsub hb vx vc,
    ofDigits_halfGap hb vx vy]

end Written

/-! ## Base 2: chains of full adders and full subtractors -/

/-- A full adder: sum `x ⊕ y ⊕ c`, carry `xy ∨ c(x ⊕ y)`. -/
def fullAdder (x y c : Bool) : Bool × Bool :=
  (xor (xor x y) c, (x && y) || (c && xor x y))

/-- A full subtractor for `x − y − b`: difference `x ⊕ y ⊕ b`, borrow `(¬x)y ∨ b¬(x ⊕ y)`. -/
def fullSubtractor (x y b : Bool) : Bool × Bool :=
  (xor (xor x y) b, (!x && y) || (b && !xor x y))

/-- `n` copies of a one-column gate, units column first: the second output of each copy is the third
    input of the next. A missing bit counts as `false`. -/
def ripple (gate : Bool → Bool → Bool → Bool × Bool) :
    Nat → Bool → List Bool → List Bool → List Bool × Bool
  | 0, c, _, _ => ([], c)
  | n + 1, c, xs, ys =>
      let g := gate (xs.headD false) (ys.headD false) c
      let r := ripple gate n g.2 xs.tail ys.tail
      (g.1 :: r.1, r.2)

private theorem headD_bits (xs : List Bool) :
    (xs.map Bool.toNat).headD 0 = (xs.headD false).toNat := by
  cases xs <;> rfl

private theorem tail_bits (xs : List Bool) : (xs.map Bool.toNat).tail = xs.tail.map Bool.toNat := by
  cases xs <;> rfl

private theorem column_add : ∀ x y c : Bool,
    (x.toNat + y.toNat + c.toNat) % 2 = (fullAdder x y c).1.toNat ∧
      (x.toNat + y.toNat + c.toNat) / 2 = (fullAdder x y c).2.toNat := by
  decide

private theorem column_sub : ∀ x y b : Bool,
    (y.toNat + b.toNat ≤ x.toNat → x.toNat - y.toNat - b.toNat = (fullSubtractor x y b).1.toNat ∧
      0 = (fullSubtractor x y b).2.toNat) ∧
    (¬y.toNat + b.toNat ≤ x.toNat →
      x.toNat + 2 - y.toNat - b.toNat = (fullSubtractor x y b).1.toNat ∧
        1 = (fullSubtractor x y b).2.toNat) := by
  decide

/-- **Ripple-carry addition**: in base 2, `n` columns of addition are a chain of `n` full adders. -/
theorem addColumns_two : ∀ (n : Nat) (c : Bool) (xs ys : List Bool),
    addColumns 2 n c.toNat (xs.map Bool.toNat) (ys.map Bool.toNat) =
      ((ripple fullAdder n c xs ys).1.map Bool.toNat, (ripple fullAdder n c xs ys).2.toNat)
  | 0, _, _, _ => rfl
  | n + 1, c, xs, ys => by
      obtain ⟨h1, h2⟩ := column_add (xs.headD false) (ys.headD false) c
      unfold addColumns
      dsimp only
      rw [headD_bits, headD_bits, tail_bits, tail_bits, h1, h2, addColumns_two n]
      rfl

/-- **Ripple-borrow subtraction**: in base 2, `n` columns of subtraction are a chain of `n` full
    subtractors. -/
theorem subColumns_two : ∀ (n : Nat) (b : Bool) (xs ys : List Bool),
    subColumns 2 n b.toNat (xs.map Bool.toNat) (ys.map Bool.toNat) =
      ((ripple fullSubtractor n b xs ys).1.map Bool.toNat,
        (ripple fullSubtractor n b xs ys).2.toNat)
  | 0, _, _, _ => rfl
  | n + 1, b, xs, ys => by
      have ih := subColumns_two n (fullSubtractor (xs.headD false) (ys.headD false) b).2
        xs.tail ys.tail
      obtain ⟨h0, h1⟩ := column_sub (xs.headD false) (ys.headD false) b
      unfold subColumns
      dsimp only
      rw [headD_bits, headD_bits, tail_bits, tail_bits]
      split
      · rename_i hc
        rw [← (h0 hc).2] at ih
        rw [(h0 hc).1, ih]
        rfl
      · rename_i hc
        rw [← (h1 hc).2] at ih
        rw [(h1 hc).1, ih]
        rfl

end CosmicCovenant.Columns
