

/-!
# Positional digit sequences in radix `R`

`digitsOf R K n` gives the `K` least-significant radix-`R` digits of `n`; `valueOf R w` gives
the number a digit sequence represents. They are mutually inverse between `Fin K → Fin R` and
`[0, R ^ K)`. The proofs are choice-free (`mod_mul_of_pos` replaces core's `Nat.mod_mul`).
-/

universe u

namespace CosmicCovenant.Abstract



/-- A `K`-digit sequence in radix `R`, least-significant digit first. -/
abbrev Digits (R K : Nat) := Fin K → Fin R

/-- The `K` least-significant radix-`R` digits of `n`. -/
def digitsOf (R : Nat) [NeZero R] : (K : Nat) → Nat → Digits R K
  | 0, _ => Fin.elim0
  | K + 1, n => fun i =>
      Fin.cases (motive := fun _ => Fin R)
        ⟨n % R, Nat.mod_lt n (Nat.pos_of_neZero R)⟩
        (fun j => digitsOf R K (n / R) j) i

/-- The number `Σ_k w_k R^k` represented by a digit sequence. -/
def valueOf (R : Nat) : {K : Nat} → Digits R K → Nat
  | 0, _ => 0
  | _ + 1, w => (w 0).val + R * valueOf R (fun i => w i.succ)

theorem valueOf_lt (R : Nat) [NeZero R] :
    {K : Nat} → (w : Digits R K) → valueOf R w < R ^ K
  | 0, _ => Nat.zero_lt_one
  | K + 1, w => by
      dsimp [valueOf]
      have hd : (w 0).val < R := (w 0).isLt
      have hTail : valueOf R (fun i => w i.succ) < R ^ K := valueOf_lt R (fun i => w i.succ)
      calc (w 0).val + R * valueOf R (fun i => w i.succ)
          < R + R * valueOf R (fun i => w i.succ) := Nat.add_lt_add_right hd _
        _ = R * (valueOf R (fun i => w i.succ) + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ R * (R ^ K) := Nat.mul_le_mul_left R hTail
        _ = R ^ (K + 1) := (Nat.pow_succ' (m := R) (n := K)).symm

/-- `x mod ab = (x mod a) + a·((x div a) mod b)` for positive `a, b` (choice-free proof). -/
theorem mod_mul_of_pos {x a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    x % (a * b) = x % a + a * (x / a % b) := by
  have h1 := Nat.div_add_mod x a
  have h2 := Nat.div_add_mod (x / a) b
  have hlt : x % a + a * (x / a % b) < a * b := by
    have hr : x % a < a := Nat.mod_lt x ha
    have hq : a * (x / a % b + 1) ≤ a * b := Nat.mul_le_mul_left a (Nat.mod_lt _ hb)
    rw [Nat.mul_add, Nat.mul_one] at hq
    omega
  have hx : a * b * (x / a / b) + (x % a + a * (x / a % b)) = x := by
    have h3 : a * (x / a) = a * b * (x / a / b) + a * (x / a % b) := by
      rw [Nat.mul_assoc, ← Nat.mul_add, h2]
    omega
  calc x % (a * b) = (a * b * (x / a / b) + (x % a + a * (x / a % b))) % (a * b) := by
        rw [hx]
    _ = (x % a + a * (x / a % b)) % (a * b) := Nat.mul_add_mod _ _ _
    _ = x % a + a * (x / a % b) := Nat.mod_eq_of_lt hlt

/-- Digits followed by value is reduction modulo `R ^ K`. -/
theorem valueOf_digitsOf (R : Nat) [NeZero R] :
    (K : Nat) → (n : Nat) → valueOf R (digitsOf R K n) = n % R ^ K
  | 0, n => by simp only [valueOf, Nat.pow_zero, Nat.mod_one]
  | K + 1, n => by
      have hR : 0 < R := Nat.pos_of_neZero R
      simp only [valueOf, digitsOf, Fin.cases_zero, Fin.cases_succ]
      rw [valueOf_digitsOf R K (n / R), Nat.pow_succ', mod_mul_of_pos hR (Nat.pow_pos hR)]

/-- Value followed by digits is the identity on digit sequences. -/
theorem digitsOf_valueOf (R : Nat) [NeZero R] :
    {K : Nat} → (w : Digits R K) → digitsOf R K (valueOf R w) = w
  | 0, _ => funext fun i => i.elim0
  | K + 1, w => by
      have hPos : 0 < R := Nat.pos_of_neZero R
      have hd : (w 0).val < R := (w 0).isLt
      have hMod : valueOf R w % R = (w 0).val := by
        dsimp [valueOf]
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      have hDiv : valueOf R w / R = valueOf R (fun i => w i.succ) := by
        dsimp [valueOf]
        rw [Nat.add_comm, Nat.mul_add_div hPos, Nat.div_eq_of_lt hd, Nat.add_zero]
      funext i
      refine Fin.cases ?_ ?_ i
      · apply Fin.ext
        simp only [digitsOf, Fin.cases_zero]
        exact hMod
      · intro j
        simp only [digitsOf, Fin.cases_succ]
        rw [hDiv, digitsOf_valueOf R (fun k => w k.succ)]

end CosmicCovenant.Abstract
