import CosmicCovenant.Abstract.Sweep

/-!
# Integer-valued states

The half-gap rule makes sense for states `F : ι → ℤ`, where amounts may be negative and there is no
floor: `intShift F u v` moves `(F u - F v) / 2` from `u` to `v` when the gap is at least `2`.

Take any `m` that is at most every listed amount and count each amount from `m` (`lift m F`). This
turns integer sweeps into natural-number sweeps with floor `0` (`lift_intSweep`, `intSweep_eq`).
Three results are carried over in this way, for every integer state: sweeps conserve the total
(`intSum_intSweep`), they fix exactly the states with `F u ≤ F v + 1` on every scheduled pair
(`intSweep_eq_self_iff`), and every sweep after the first `E / 2` changes nothing, where
`E = Σ F² - ⌊(Σ F)² / n⌋` (`intSweep_settled_from`).
-/

universe u

namespace CosmicCovenant.Abstract

/-- Half of the integer gap `x − y`, or `0` when the gap is below `2`. -/
def intHalfGap (x y : Int) : Int := if y + 2 ≤ x then (x - y) / 2 else 0

section Integers

variable {ι : Type u}

/-- The amounts of `F` counted from `m`, as natural numbers; `0` for an amount below `m`. -/
def lift (m : Int) (F : ι → Int) (i : ι) : Nat := (F i - m).toNat

theorem lift_spec {m : Int} {F : ι → Int} {i : ι} (h : m ≤ F i) :
    m + ((lift m F i : Nat) : Int) = F i := by
  unfold lift
  omega

theorem exists_lower (F : ι → Int) : ∀ L : List ι, ∃ m : Int, ∀ i ∈ L, m ≤ F i
  | [] => ⟨0, fun _ h => nomatch h⟩
  | x :: rest => by
      obtain ⟨m, hm⟩ := exists_lower F rest
      by_cases h : m ≤ F x
      · refine ⟨m, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact h
        · exact hm i hi'
      · refine ⟨F x, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact Int.le_refl _
        · have := hm i hi'
          omega

/-- Integer sum over a list. -/
def intSum (L : List ι) (F : ι → Int) : Int := (L.map F).foldr (· + ·) 0

theorem intSum_cons (x : ι) (L : List ι) (F : ι → Int) :
    intSum (x :: L) F = F x + intSum L F := rfl

theorem intSum_lift {m : Int} {F : ι → Int} : ∀ L : List ι, (∀ i ∈ L, m ≤ F i) →
    intSum L F = (L.length : Int) * m + ((sumOver L (lift m F) : Nat) : Int)
  | [], _ => by
      rw [sumOver_nil]
      show (0 : Int) = ((0 : Nat) : Int) * m + ((0 : Nat) : Int)
      omega
  | x :: rest, h => by
      have ih := intSum_lift rest (fun i hi => h i (List.mem_cons.mpr (Or.inr hi)))
      have hx := lift_spec (h x (List.mem_cons.mpr (Or.inl rfl)))
      have hn : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [intSum_cons, sumOver_cons, List.length_cons, ih, hn, Int.add_mul, Int.one_mul]
      omega

variable [DecidableEq ι]

/-- Integer half-gap move from `u` to `v`. -/
def intShift (F : ι → Int) (u v : ι) (k : ι) : Int :=
  if k = u then F u - intHalfGap (F u) (F v)
  else if k = v then F v + intHalfGap (F u) (F v)
  else F k

/-- Apply `intShift` along a list of index pairs, left to right. -/
def intSweep : List (ι × ι) → (ι → Int) → (ι → Int)
  | [], F => F
  | (u, v) :: rest, F => intSweep rest (intShift F u v)

theorem lift_intShift {m : Int} {F : ι → Int} {u v : ι} (hu : m ≤ F u) (hv : m ≤ F v) :
    lift m (intShift F u v) = guardedShift 0 (lift m F) u v := by
  funext k
  unfold guardedShift shift shiftAmount halfGap lift intShift intHalfGap
  by_cases hku : k = u
  · rw [if_pos' hku, if_pos' hku]
    split <;> split <;> omega
  · rw [if_neg' hku, if_neg' hku]
    by_cases hkv : k = v
    · rw [if_pos' hkv, if_pos' hkv]
      split <;> split <;> omega
    · rw [if_neg' hkv, if_neg' hkv]

theorem intShift_ge {m : Int} {F : ι → Int} {u v k : ι} (hu : m ≤ F u) (hv : m ≤ F v)
    (hk : m ≤ F k) : m ≤ intShift F u v k := by
  unfold intShift intHalfGap
  by_cases hku : k = u
  · rw [if_pos' hku]
    split <;> omega
  · rw [if_neg' hku]
    by_cases hkv : k = v
    · rw [if_pos' hkv]
      split <;> omega
    · rw [if_neg' hkv]
      exact hk

theorem intSweep_ge {L : List ι} {m : Int} : ∀ (pairs : List (ι × ι)), Supported L pairs →
    ∀ F : ι → Int, (∀ i ∈ L, m ≤ F i) → ∀ i ∈ L, m ≤ intSweep pairs F i
  | [], _, _, h => h
  | (u, v) :: rest, hS, F, h => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons hS
      exact intSweep_ge rest hRest _ (fun i hi => intShift_ge (h u hu) (h v hv) (h i hi))

/-- **Translation.** Let `m` be at most every listed amount. Counting from `m` turns an integer
    sweep into the natural-number sweep with floor `0`. -/
theorem lift_intSweep {L : List ι} {m : Int} : ∀ (pairs : List (ι × ι)), Supported L pairs →
    ∀ F : ι → Int, (∀ i ∈ L, m ≤ F i) → lift m (intSweep pairs F) = sweep 0 pairs (lift m F)
  | [], _, _, _ => rfl
  | (u, v) :: rest, hS, F, h => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons hS
      show lift m (intSweep rest (intShift F u v)) = sweep 0 rest (guardedShift 0 (lift m F) u v)
      rw [lift_intSweep rest hRest _ (fun i hi => intShift_ge (h u hu) (h v hv) (h i hi)),
        lift_intShift (h u hu) (h v hv)]

/-- **Translation, read back.** Let `m` be at most every listed amount. On listed accounts an integer
    sweep gives `m` plus the natural-number sweep, with floor `0`, of the amounts counted from
    `m`. -/
theorem intSweep_eq {L : List ι} (pairs : List (ι × ι)) (hS : Supported L pairs) {m : Int}
    {F : ι → Int} (hm : ∀ i ∈ L, m ≤ F i) :
    ∀ i ∈ L, intSweep pairs F i = m + ((sweep 0 pairs (lift m F) i : Nat) : Int) := by
  intro i hi
  rw [← lift_intSweep pairs hS F hm]
  exact (lift_spec (intSweep_ge pairs hS F hm i hi)).symm

/-- Integer sweeps conserve the total, from any integer state. -/
theorem intSum_intSweep {L : List ι} (hL : L.Nodup) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → Int) : intSum L (intSweep pairs F) = intSum L F := by
  obtain ⟨m, hm⟩ := exists_lower F L
  rw [intSum_lift L hm, intSum_lift L (intSweep_ge pairs hS F hm), lift_intSweep pairs hS F hm,
    sweep_sumOver hL 0 pairs hS]

theorem intSweep_other {L : List ι} {k : ι} (hk : k ∉ L) : ∀ (pairs : List (ι × ι)),
    Supported L pairs → ∀ F : ι → Int, intSweep pairs F k = F k
  | [], _, _ => rfl
  | (u, v) :: rest, hS, F => by
      obtain ⟨⟨hu, hv⟩, hRest⟩ := supported_cons hS
      show intSweep rest (intShift F u v) k = F k
      rw [intSweep_other hk rest hRest]
      unfold intShift
      rw [if_neg' (fun h : k = u => hk (h ▸ hu)), if_neg' (fun h : k = v => hk (h ▸ hv))]

-- An integer sweep fixes a state when the sweep of its amounts counted from `m` fixes them.
theorem intSweep_fixed_iff_lift {L : List ι} (pairs : List (ι × ι)) (hS : Supported L pairs)
    {m : Int} {F : ι → Int} (hm : ∀ i ∈ L, m ≤ F i) :
    intSweep pairs F = F ↔ sweep 0 pairs (lift m F) = lift m F := by
  constructor
  · intro h
    rw [← lift_intSweep pairs hS F hm, h]
  · intro h
    funext i
    by_cases hi : i ∈ L
    · rw [intSweep_eq pairs hS hm i hi, h]
      exact lift_spec (hm i hi)
    · exact intSweep_other hi pairs hS F

/-- An integer sweep leaves `F` unchanged exactly when `F u ≤ F v + 1` on every scheduled pair
    `(u, v)`. -/
theorem intSweep_eq_self_iff (pairs : List (ι × ι)) (F : ι → Int) :
    intSweep pairs F = F ↔ ∀ e ∈ pairs, F e.1 ≤ F e.2 + 1 := by
  obtain ⟨L, _, hS⟩ := exists_support pairs
  obtain ⟨m, hm⟩ := exists_lower F L
  rw [intSweep_fixed_iff_lift pairs hS hm,
    sweep_eq_self_iff_balanced 0 pairs (lift m F) (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h e he
    have h1 := lift_spec (hm e.1 (hS e he).1)
    have h2 := lift_spec (hm e.2 (hS e he).2)
    have h3 := h e he
    omega
  · intro h e he
    have h1 := lift_spec (hm e.1 (hS e he).1)
    have h2 := lift_spec (hm e.2 (hS e he).2)
    have h3 := h e he
    omega

/-! ### The excess of an integer state -/

omit [DecidableEq ι] in
theorem intSum_sq_lift {m : Int} {F : ι → Int} : ∀ L : List ι, (∀ i ∈ L, m ≤ F i) →
    intSum L (fun i => F i * F i) = (L.length : Int) * (m * m) +
      2 * (m * ((sumOver L (lift m F) : Nat) : Int)) + ((sqSumOver L (lift m F) : Nat) : Int)
  | [], _ => by
      show (0 : Int) = ((0 : Nat) : Int) * (m * m) + 2 * (m * ((0 : Nat) : Int)) + ((0 : Nat) : Int)
      rw [show ((0 : Nat) : Int) = 0 from rfl, Int.zero_mul, Int.mul_zero]
      rfl
  | x :: rest, h => by
      have ih := intSum_sq_lift rest (fun i hi => h i (List.mem_cons.mpr (Or.inr hi)))
      have hx := lift_spec (h x (List.mem_cons.mpr (Or.inl rfl)))
      have hn : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [intSum_cons, sumOver_cons, sqSumOver_cons, List.length_cons, ih]
      generalize lift m F x = y at *
      have hsq : ((y * y : Nat) : Int) = (y : Int) * (y : Int) := rfl
      have hsum : ((y + sumOver rest (lift m F) : Nat) : Int) =
          (y : Int) + ((sumOver rest (lift m F) : Nat) : Int) := rfl
      have hq : ((y * y + sqSumOver rest (lift m F) : Nat) : Int) =
          (y : Int) * (y : Int) + ((sqSumOver rest (lift m F) : Nat) : Int) := rfl
      rw [hsum, hq, hn, ← hx]
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_comm (y : Int) m]
      omega

/-- The excess `Σ F² - ⌊(Σ F)² / |L|⌋` of an integer state. -/
def intExcess (L : List ι) (F : ι → Int) : Int :=
  intSum L (fun i => F i * F i) - intSum L F * intSum L F / (L.length : Int)

omit [DecidableEq ι] in
-- Counting from another level does not change the excess.
theorem excess_lift {m : Int} {F : ι → Int} : ∀ {L : List ι}, (∀ i ∈ L, m ≤ F i) →
    ((excessPotential L (lift m F) : Nat) : Int) = intExcess L F
  | [], _ => by
      rw [(excessPotential_eq_zero_iff [] (lift m F)).2 (fun _ hi => nomatch hi)]
      show ((0 : Nat) : Int) = 0 - 0 * 0 / ((0 : Nat) : Int)
      decide
  | x :: rest, hm => by
      have hle := sq_sumOver_div_le (lift m F) (x :: rest)
      have hn : ((x :: rest).length : Int) ≠ 0 := by
        rw [List.length_cons]
        omega
      unfold intExcess
      rw [intSum_sq_lift _ hm, intSum_lift _ hm]
      unfold excessPotential
      generalize sumOver (x :: rest) (lift m F) = S at *
      generalize sqSumOver (x :: rest) (lift m F) = Q at *
      generalize (x :: rest).length = n at *
      have hcast : ((S * S / n : Nat) : Int) = (S : Int) * (S : Int) / (n : Int) := rfl
      have a1 : (n : Int) * m * ((n : Int) * m) = (n : Int) * ((n : Int) * (m * m)) := by
        rw [Int.mul_assoc, Int.mul_left_comm m (n : Int) m]
      have a2 : (n : Int) * m * (S : Int) = (n : Int) * (m * (S : Int)) := Int.mul_assoc _ _ _
      have a3 : (S : Int) * ((n : Int) * m) = (n : Int) * (m * (S : Int)) := by
        rw [Int.mul_comm (S : Int), Int.mul_assoc]
      have a4 : (n : Int) * (2 * (m * (S : Int))) = 2 * ((n : Int) * (m * (S : Int))) :=
        Int.mul_left_comm _ _ _
      have hexp : ((n : Int) * m + (S : Int)) * ((n : Int) * m + (S : Int)) =
          (S : Int) * (S : Int) + (n : Int) * ((n : Int) * (m * m) + 2 * (m * (S : Int))) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add (S : Int), Int.mul_add (n : Int), a1, a2, a3, a4]
        omega
      rw [hexp, Int.add_mul_ediv_left _ _ hn, ← hcast]
      omega

theorem iter_intSweep_ge {L : List ι} {m : Int} (pairs : List (ι × ι)) (hS : Supported L pairs)
    (k : Nat) (F : ι → Int) (hm : ∀ i ∈ L, m ≤ F i) : ∀ i ∈ L, m ≤ iter (intSweep pairs) k F i :=
  iter_preserves (intSweep pairs) (fun G => ∀ i ∈ L, m ≤ G i) (intSweep_ge pairs hS) k F hm

theorem lift_iter_intSweep {L : List ι} {m : Int} (pairs : List (ι × ι)) (hS : Supported L pairs) :
    ∀ (k : Nat) (F : ι → Int), (∀ i ∈ L, m ≤ F i) →
      lift m (iter (intSweep pairs) k F) = iter (sweep 0 pairs) k (lift m F)
  | 0, _, _ => rfl
  | k + 1, F, hm => by
      show lift m (iter (intSweep pairs) k (intSweep pairs F)) =
        iter (sweep 0 pairs) k (sweep 0 pairs (lift m F))
      rw [lift_iter_intSweep pairs hS k _ (intSweep_ge pairs hS F hm), lift_intSweep pairs hS F hm]

/-- **Integer sweeps settle, and stay settled.** With `E` the excess of the starting state, every
    sweep after the first `E / 2` changes nothing, from any integer state. -/
theorem intSweep_settled_from {L : List ι} (hL : L.Nodup) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → Int) {k : Nat} (hk : intExcess L F / 2 ≤ (k : Int)) :
    intSweep pairs (iter (intSweep pairs) k F) = iter (intSweep pairs) k F := by
  obtain ⟨m, hm⟩ := exists_lower F L
  rw [← excess_lift hm] at hk
  rw [intSweep_fixed_iff_lift pairs hS (iter_intSweep_ge pairs hS k F hm),
    lift_iter_intSweep pairs hS k F hm]
  exact sweep_settled_from hL 0 pairs hS (lift m F) (by omega)

-- Amounts (−7, 5, 0) with the pairs 1 → 0 and 1 → 2: one sweep gives (−1, −1, 0), total −2.
example : [0, 1, 2].map (intSweep [((1 : Nat), 0), (1, 2)]
    (fun i => if i = 0 then -7 else if i = 1 then 5 else 0)) = [-1, -1, 0] := by decide

end Integers

end CosmicCovenant.Abstract
