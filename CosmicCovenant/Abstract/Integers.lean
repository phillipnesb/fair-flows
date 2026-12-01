import CosmicCovenant.Abstract.Sweep

/-!
# Integer-valued states

The bounded half-gap dynamics make sense for states `F : ι → ℤ` with no lower bound at all:
`intShift F u v` moves `(F u − F v) / 2` from `u` to `v` when the gap is at least `2`.
For any `m` below every value, translating by `m` turns the integer dynamics into the
natural-number dynamics with lower bound `0` (`intSweep_eq`). Every `ℕ` result therefore
transfers: integer sweeps conserve the integer total, their fixed points are exactly the
balanced states, and repeated integer sweeps stabilise within half the excess potential of
the translated state.
-/

universe u

namespace CosmicCovenant.Abstract

/-- Half of the integer gap `x − y`, or `0` when the gap is below `2`. -/
def intHalfGap (x y : Int) : Int := if y + 2 ≤ x then (x - y) / 2 else 0

section Integers

variable {ι : Type u}

/-- Translate a state bounded below by `m` to a natural-valued state. -/
def lift (m : Int) (F : ι → Int) (i : ι) : Nat := (F i - m).toNat

theorem lift_spec {m : Int} {F : ι → Int} (hm : ∀ i, m ≤ F i) (i : ι) :
    m + ((lift m F i : Nat) : Int) = F i := by
  unfold lift
  have := hm i
  omega

theorem lift_translate (m : Int) (g : ι → Nat) :
    lift m (fun i => m + ((g i : Nat) : Int)) = g := by
  funext i
  unfold lift
  dsimp only
  omega

/-- Integer sum over a list. -/
def intSum (L : List ι) (F : ι → Int) : Int := (L.map F).foldr (· + ·) 0

theorem intSum_translate (m : Int) (g : ι → Nat) : ∀ L : List ι,
    intSum L (fun i => m + ((g i : Nat) : Int)) =
      intSum L (fun _ => m) + ((sumOver L g : Nat) : Int)
  | [] => by
      show (0 : Int) = 0 + ((sumOver [] g : Nat) : Int)
      rw [sumOver_nil]
      rfl
  | x :: rest => by
      have ih := intSum_translate m g rest
      show (m + ((g x : Nat) : Int)) + intSum rest (fun i => m + ((g i : Nat) : Int)) =
        (m + intSum rest (fun _ => m)) + ((sumOver (x :: rest) g : Nat) : Int)
      rw [sumOver_cons, ih]
      omega

variable [DecidableEq ι]

/-- Integer bounded half-gap shift from `u` to `v`. -/
def intShift (F : ι → Int) (u v : ι) (k : ι) : Int :=
  if k = u then F u - intHalfGap (F u) (F v)
  else if k = v then F v + intHalfGap (F u) (F v)
  else F k

/-- Apply `intShift` along a list of index pairs. -/
def intSweep : List (ι × ι) → (ι → Int) → (ι → Int)
  | [], F => F
  | (u, v) :: rest, F => intSweep rest (intShift F u v)

/-- **Translation.** Above any lower bound `m`, one integer shift is the natural-number guarded
    shift (lower bound `0`) of the translated state, translated back. -/
theorem intShift_eq {m : Int} {F : ι → Int} (hm : ∀ i, m ≤ F i) (u v : ι) :
    intShift F u v = fun k => m + ((guardedShift 0 (lift m F) u v k : Nat) : Int) := by
  funext k
  have hu := hm u
  have hv := hm v
  have hk := hm k
  unfold intShift guardedShift shift shiftAmount halfGap intHalfGap lift
  by_cases hku : k = u
  · subst hku
    simp only [↓reduceIte]
    split <;> split <;> omega
  · by_cases hkv : k = v
    · subst hkv
      simp only [hku, ↓reduceIte]
      split <;> split <;> omega
    · simp only [hku, hkv, ↓reduceIte]
      omega

theorem intShift_lower_bound {m : Int} {F : ι → Int} (hm : ∀ i, m ≤ F i) (u v : ι) :
    ∀ k, m ≤ intShift F u v k := by
  intro k
  rw [intShift_eq hm u v]
  dsimp only
  omega

theorem lift_intShift {m : Int} {F : ι → Int} (hm : ∀ i, m ≤ F i) (u v : ι) :
    lift m (intShift F u v) = guardedShift 0 (lift m F) u v := by
  rw [intShift_eq hm u v, lift_translate]

/-- **Translation for sweeps.** -/
theorem intSweep_eq (m : Int) : ∀ (pairs : List (ι × ι)) (F : ι → Int), (∀ i, m ≤ F i) →
    intSweep pairs F = fun k => m + ((sweep 0 pairs (lift m F) k : Nat) : Int)
  | [], F, hm => funext fun k => (lift_spec hm k).symm
  | (u, v) :: rest, F, hm => by
      show intSweep rest (intShift F u v) =
        fun k => m + ((sweep 0 rest (guardedShift 0 (lift m F) u v) k : Nat) : Int)
      rw [intSweep_eq m rest _ (intShift_lower_bound hm u v), lift_intShift hm u v]

theorem intSweep_lower_bound {m : Int} {F : ι → Int} (hm : ∀ i, m ≤ F i)
    (pairs : List (ι × ι)) : ∀ k, m ≤ intSweep pairs F k := by
  intro k
  rw [intSweep_eq m pairs F hm]
  dsimp only
  omega

/-- **Translation for iterates.** -/
theorem iter_intSweep_eq (m : Int) (pairs : List (ι × ι)) :
    ∀ (k : Nat) (F : ι → Int), (∀ i, m ≤ F i) →
      iter (intSweep pairs) k F = fun i => m + ((iter (sweep 0 pairs) k (lift m F) i : Nat) : Int)
  | 0, F, hm => funext fun i => (lift_spec hm i).symm
  | k + 1, F, hm => by
      show iter (intSweep pairs) k (intSweep pairs F) =
        fun i => m + ((iter (sweep 0 pairs) k (sweep 0 pairs (lift m F)) i : Nat) : Int)
      rw [iter_intSweep_eq m pairs k _ (intSweep_lower_bound hm pairs), intSweep_eq m pairs F hm,
        lift_translate]

/-- Integer sweeps conserve the integer total. -/
theorem intSum_intSweep {L : List ι} (hL : L.Nodup) (pairs : List (ι × ι))
    (hS : Supported L pairs) {m : Int} {F : ι → Int} (hm : ∀ i, m ≤ F i) :
    intSum L (intSweep pairs F) = intSum L F := by
  have hF : F = fun i => m + ((lift m F i : Nat) : Int) := funext fun i => (lift_spec hm i).symm
  rw [intSweep_eq m pairs F hm, intSum_translate, sweep_sumOver hL 0 pairs hS]
  conv => rhs; rw [hF]
  rw [intSum_translate]

/-- Fixed points of integer sweeps are exactly the states with `F u ≤ F v + 1` on every pair. -/
theorem intSweep_eq_self_iff {L : List ι} (hL : L.Nodup) (pairs : List (ι × ι))
    (hS : Supported L pairs) {m : Int} {F : ι → Int} (hm : ∀ i, m ≤ F i) :
    intSweep pairs F = F ↔ ∀ e ∈ pairs, F e.1 ≤ F e.2 + 1 := by
  have hbal := sweep_eq_self_iff_balanced hL 0 pairs hS (lift m F) (fun _ => Nat.zero_le _)
  rw [intSweep_eq m pairs F hm]
  constructor
  · intro h e he
    have hfix : sweep 0 pairs (lift m F) = lift m F := by
      funext i
      have := congrFun h i
      have := lift_spec hm i
      omega
    have := hbal.1 hfix e he
    have h1 := lift_spec hm e.1
    have h2 := lift_spec hm e.2
    omega
  · intro h
    have hfix := hbal.2 (fun e he => by
      have := h e he
      have h1 := lift_spec hm e.1
      have h2 := lift_spec hm e.2
      omega)
    funext i
    rw [hfix]
    exact lift_spec hm i

/-- Repeated integer sweeps stabilise within half the excess potential of the translated state. -/
theorem intSweep_stabilises {L : List ι} (hL : L.Nodup) (pairs : List (ι × ι))
    (hS : Supported L pairs) {m : Int} {F : ι → Int} (hm : ∀ i, m ≤ F i) :
    ∃ k, k ≤ excessPotential L (lift m F) / 2 ∧
      intSweep pairs (iter (intSweep pairs) k F) = iter (intSweep pairs) k F := by
  obtain ⟨k, hk, hfix⟩ := sweep_stabilises_excess hL 0 pairs hS (lift m F)
  refine ⟨k, hk, ?_⟩
  have hmk : ∀ i, m ≤ iter (intSweep pairs) k F i := by
    intro i
    rw [iter_intSweep_eq m pairs k F hm]
    dsimp only
    omega
  rw [intSweep_eq m pairs _ hmk, iter_intSweep_eq m pairs k F hm, lift_translate, hfix]

end Integers

end CosmicCovenant.Abstract
