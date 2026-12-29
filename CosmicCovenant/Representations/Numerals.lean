import CosmicCovenant.Algebra

/-!
# Positional numerals

For a base `b ≥ 2`, `toDigits b n` writes `n` in base `b`, most significant digit first and without
leading zeros (`[0]` for zero), the way people write numbers in base 10. `ofDigits b ds` reads a
digit string back by Horner's rule `((d₀·b + d₁)·b + d₂)…`.

* `ofDigits_toDigits`: reading back what was written returns the number.
* `toDigits_lt`, `toDigits_head`, `toDigits_zero`: every digit is below the base, the first digit of
  a positive number is not `0`, and zero is written `[0]`.
* `ofDigits_cons`: positional expansion `d·b^k + rest`.
* `ofDigits_lt`: `k` digits below `b` denote a number below `b^k`.
* `last_digits`: the last `K` digits of `n` denote `n mod b^K`.
* `decimal` and `binary` are the cases `b = 10` and `b = 2`.
-/

namespace CosmicCovenant.Numerals

/-- Read a digit list, most significant first, in base `b` (Horner's rule). -/
def ofDigits (b : Nat) (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * b + d) 0

/-- Digits of `n` in base `b` using at most `fuel` steps (most significant first). -/
def toDigitsAux (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n < b then [n] else toDigitsAux b fuel (n / b) ++ [n % b]

/-- Digits of `n` in base `b ≥ 2`, most significant first, without leading zeros. -/
def toDigits (b n : Nat) : List Nat := toDigitsAux b (n + 1) n

/-- Decimal numeral of `n`. -/
abbrev decimal (n : Nat) : List Nat := toDigits 10 n

/-- Binary numeral of `n`. -/
abbrev binary (n : Nat) : List Nat := toDigits 2 n

theorem foldl_horner (b : Nat) : ∀ (ds : List Nat) (acc : Nat),
    ds.foldl (fun a d => a * b + d) acc = acc * b ^ ds.length + ofDigits b ds
  | [], acc => by
      show acc = acc * b ^ 0 + 0
      rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | d :: ds, acc => by
      show ds.foldl (fun a d => a * b + d) (acc * b + d) =
        acc * b ^ (ds.length + 1) + ds.foldl (fun a d => a * b + d) (0 * b + d)
      rw [foldl_horner b ds (acc * b + d), foldl_horner b ds (0 * b + d), Nat.zero_mul,
        Nat.zero_add, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b, Nat.add_assoc]

/-- **Positional expansion.** `ofDigits b (d :: ds) = d · b^|ds| + ofDigits b ds`. -/
theorem ofDigits_cons (b d : Nat) (ds : List Nat) :
    ofDigits b (d :: ds) = d * b ^ ds.length + ofDigits b ds := by
  show ds.foldl (fun a d => a * b + d) (0 * b + d) = _
  rw [foldl_horner, Nat.zero_mul, Nat.zero_add]

theorem ofDigits_nil (b : Nat) : ofDigits b [] = 0 := rfl

theorem ofDigits_append (b : Nat) (xs ys : List Nat) :
    ofDigits b (xs ++ ys) = ofDigits b xs * b ^ ys.length + ofDigits b ys := by
  unfold ofDigits
  rw [List.foldl_append, foldl_horner]
  rfl

/-- Appending a digit multiplies by the base and adds the digit. -/
theorem ofDigits_append_digit (b : Nat) (ds : List Nat) (d : Nat) :
    ofDigits b (ds ++ [d]) = ofDigits b ds * b + d := by
  unfold ofDigits
  rw [List.foldl_append]
  rfl

/-- `k` digits below `b` encode a number below `b ^ k`. -/
theorem ofDigits_lt (b : Nat) : ∀ ds : List Nat, (∀ d ∈ ds, d < b) →
    ofDigits b ds < b ^ ds.length
  | [], _ => Nat.zero_lt_one
  | d :: ds, h => by
      rw [ofDigits_cons, List.length_cons, Nat.pow_succ]
      have hd : d < b := h d (List.mem_cons.mpr (Or.inl rfl))
      have hr := ofDigits_lt b ds (fun e he => h e (List.mem_cons.mpr (Or.inr he)))
      have hm : d * b ^ ds.length + b ^ ds.length ≤ b ^ ds.length * b := by
        rw [Nat.mul_comm (b ^ ds.length) b, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hd
      omega

theorem toDigitsAux_spec (b : Nat) (hb : 2 ≤ b) : ∀ (fuel n : Nat), n < fuel →
    ofDigits b (toDigitsAux b fuel n) = n ∧ ∀ d ∈ toDigitsAux b fuel n, d < b
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, h => by
      unfold toDigitsAux
      by_cases hn : n < b
      · rw [if_pos' hn]
        refine ⟨?_, fun d hd => ?_⟩
        · show 0 * b + n = n
          rw [Nat.zero_mul, Nat.zero_add]
        · rcases List.mem_cons.mp hd with rfl | h'
          · exact hn
          · exact nomatch h'
      · rw [if_neg' hn]
        have hdiv : n / b < fuel := by
          have : n / b < n := Nat.div_lt_self (by omega) (by omega)
          omega
        obtain ⟨ih1, ih2⟩ := toDigitsAux_spec b hb fuel (n / b) hdiv
        refine ⟨?_, fun d hd => ?_⟩
        · rw [ofDigits_append_digit, ih1, Nat.mul_comm]
          exact Nat.div_add_mod n b
        · rcases List.mem_append.mp hd with h' | h'
          · exact ih2 d h'
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact Nat.mod_lt _ (by omega)
            · exact nomatch h''

theorem toDigitsAux_head (b : Nat) (hb : 2 ≤ b) : ∀ (fuel n : Nat), n < fuel → 0 < n →
    ∃ d ds, toDigitsAux b fuel n = d :: ds ∧ 0 < d
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, h, hn => by
      unfold toDigitsAux
      by_cases hlt : n < b
      · rw [if_pos' hlt]
        exact ⟨n, [], rfl, hn⟩
      · rw [if_neg' hlt]
        have hdiv : n / b < fuel := by
          have : n / b < n := Nat.div_lt_self hn hb
          omega
        have hpos : 0 < n / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        obtain ⟨d, ds, e, hd⟩ := toDigitsAux_head b hb fuel (n / b) hdiv hpos
        exact ⟨d, ds ++ [n % b], by rw [e]; rfl, hd⟩

/-- **Roundtrip.** Reading back the base-`b` numeral of `n` gives `n` (any base `b ≥ 2`). -/
theorem ofDigits_toDigits (b n : Nat) (hb : 2 ≤ b) : ofDigits b (toDigits b n) = n :=
  (toDigitsAux_spec b hb (n + 1) n (Nat.lt_succ_self n)).1

/-- Every digit of a base-`b` numeral is below `b`. -/
theorem toDigits_lt (b n : Nat) (hb : 2 ≤ b) : ∀ d ∈ toDigits b n, d < b :=
  (toDigitsAux_spec b hb (n + 1) n (Nat.lt_succ_self n)).2

/-- **No leading zeros.** The numeral of a positive number starts with a positive digit. -/
theorem toDigits_head (b n : Nat) (hb : 2 ≤ b) (hn : 0 < n) :
    ∃ d ds, toDigits b n = d :: ds ∧ 0 < d :=
  toDigitsAux_head b hb (n + 1) n (Nat.lt_succ_self n) hn

/-- Zero is written `[0]`. -/
theorem toDigits_zero {b : Nat} (hb : 0 < b) : toDigits b 0 = [0] := by
  show (if 0 < b then [0] else toDigitsAux b 0 (0 / b) ++ [0 % b]) = [0]
  exact if_pos' hb

/-- A number is below `b ^ (number of its digits)`. -/
theorem lt_pow_length (b n : Nat) (hb : 2 ≤ b) : n < b ^ (toDigits b n).length := by
  have h := ofDigits_lt b (toDigits b n) (toDigits_lt b n hb)
  rw [ofDigits_toDigits b n hb] at h
  exact h

theorem ofDigits_last {b : Nat} (hb : 0 < b) {ds : List Nat} (hv : ∀ d ∈ ds, d < b) (K : Nat) :
    ofDigits b (ds.drop (ds.length - K)) = ofDigits b ds % b ^ K := by
  have hlt := ofDigits_lt b (ds.drop (ds.length - K)) (fun d hd => hv d (List.mem_of_mem_drop hd))
  have e := ofDigits_append b (ds.take (ds.length - K)) (ds.drop (ds.length - K))
  rw [List.take_append_drop] at e
  rw [List.length_drop] at hlt e
  rcases Nat.le_total K ds.length with h | h
  · rw [Nat.sub_sub_self h] at hlt e
    rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rw [Nat.sub_eq_zero_of_le h, List.drop_zero, Nat.sub_zero] at hlt
    rw [Nat.sub_eq_zero_of_le h, List.drop_zero]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right hb h))).symm

/-- **The last `K` digits** of the base-`b` numeral of `n` denote `n mod b^K`. -/
theorem last_digits (b n K : Nat) (hb : 2 ≤ b) :
    ofDigits b ((toDigits b n).drop ((toDigits b n).length - K)) = n % b ^ K := by
  rw [ofDigits_last (Nat.lt_of_lt_of_le (by decide) hb) (toDigits_lt b n hb),
    ofDigits_toDigits b n hb]

/-- Decimal roundtrip. -/
theorem ofDigits_decimal (n : Nat) : ofDigits 10 (decimal n) = n :=
  ofDigits_toDigits 10 n (by decide)

/-- Binary roundtrip. -/
theorem ofDigits_binary (n : Nat) : ofDigits 2 (binary n) = n :=
  ofDigits_toDigits 2 n (by decide)

/-- Every decimal digit is one of `0 … 9`. -/
theorem decimal_digit_lt (n : Nat) : ∀ d ∈ decimal n, d < 10 :=
  toDigits_lt 10 n (by decide)

/-- Every binary digit is a bit `0` or `1`. -/
theorem binary_digit_lt (n : Nat) : ∀ d ∈ binary n, d < 2 :=
  toDigits_lt 2 n (by decide)

/-- The decimal and the binary numeral of `n` denote the same number. -/
theorem decimal_eq_binary (n : Nat) : ofDigits 10 (decimal n) = ofDigits 2 (binary n) := by
  rw [ofDigits_decimal, ofDigits_binary]

/-- A number with a `k`-bit binary numeral fits a `k`-bit register. -/
theorem lt_two_pow_binary_length (n : Nat) : n < 2 ^ (binary n).length :=
  lt_pow_length 2 n (by decide)

end CosmicCovenant.Numerals
