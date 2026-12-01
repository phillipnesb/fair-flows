import CosmicCovenant.Algebra
import CosmicCovenant.Abstract.Quadratic

/-!
# Stage game and pairwise potential (protocol vocabulary)

The two-strategy stage game `payoff` over any truncated ordered monoid, its equilibrium
facts, and the pairwise potential `pairEnergy`. Every proof reduces to `Algebra` or
`Abstract.Quadratic`:

* deviation from mutual Care is unprofitable when the penalty covers the surplus
  (`s ≤ p → (b + s) - p ≤ b`);
* with a cancellation axiom, mutual Care is the **unique strict** symmetric equilibrium,
  while mutual Defect is only a weak one;
* in the repeated game against a grim-trigger opponent, defecting with `r` rounds left is
  unprofitable exactly when `S ≤ P + r·B`.
-/

universe u

namespace CosmicCovenant

open CosmicCovenant.Algebra

/-- Two-element strategy set. -/
inductive Strategy
  | Care
  | Defect
  deriving Repr, BEq, DecidableEq

/-- Stage-game payoff with benefit `B`, surplus `S`, penalty `P`. -/
def payoff {α : Type u} [OrderedTruncMonoid α] (mine theirs : Strategy) (B S P : α) : α :=
  match mine, theirs with
  | .Care,   .Care   => B
  | .Care,   .Defect => 0
  | .Defect, .Care   => (B + S) - P
  | .Defect, .Defect => 0

/-- Instance of `s ≤ p → (b + s) - p ≤ b`. -/
theorem care_nash_equilibrium {α : Type u} [OrderedTruncMonoid α] {B S P : α}
    (hPenalty : S ≤ P) :
    payoff .Defect .Care B S P ≤ payoff .Care .Care B S P :=
  OrderedTruncMonoid.sub_le_self_of_le hPenalty

theorem care_pareto_optimal {α : Type u} [OrderedTruncMonoid α] {B S P : α}
    (hBenefit : (0 : α) < B) :
    payoff .Defect .Defect B S P < payoff .Care .Care B S P ∧
      payoff .Care .Defect B S P < payoff .Care .Care B S P :=
  ⟨hBenefit, hBenefit⟩

def iteratedPayoff {α : Type u} [OrderedTruncMonoid α]
    (hist : List (Strategy × Strategy)) (B S P : α) : α :=
  foldSum (hist.map (fun p => payoff p.1 p.2 B S P))

/-- Pointwise inequality lifted to finite sums. -/
theorem iterated_care_dominates_unilateral_deviation {α : Type u} [OrderedTruncMonoid α]
    {B S P : α} (hPenalty : S ≤ P) (hist : List (Strategy × Strategy)) :
    iteratedPayoff (hist.map (fun p => (.Defect, p.2))) B S P ≤
      iteratedPayoff (hist.map (fun p => (.Care, p.2))) B S P := by
  unfold iteratedPayoff
  rw [List.map_map, List.map_map]
  apply foldSum_pointwise_le
  intro ⟨_, theirs⟩ _
  cases theirs
  · exact care_nash_equilibrium hPenalty
  · exact OrderedCommMonoid.le_refl 0

theorem sanctuary_shock_healing {α : Type u} [OrderedTruncMonoid α]
    {harm shock xi_max eta gamma : α}
    (hHarm : harm ≤ eta) (hShock : shock ≤ xi_max) (hResilience : xi_max + eta ≤ gamma) :
    (harm + shock) - gamma = 0 := by
  apply OrderedTruncMonoid.sub_eq_zero_of_le
  have h1 : harm + shock ≤ eta + xi_max := add_le_add hHarm hShock
  rw [OrderedCommMonoid.add_comm eta xi_max] at h1
  exact OrderedCommMonoid.le_trans h1 hResilience

def pairEnergy (a b : Nat) : Nat := a * a + b * b

def optimalDelta (a b : Nat) : Nat := (a - b) / 2

theorem conservation_of_flourishing {a b : Nat} (hLe : b ≤ a) :
    let δ := optimalDelta a b
    (a - δ) + (b + δ) = a + b := by
  dsimp [optimalDelta]
  omega

theorem pairEnergy_drop_exact (a b d : Nat) (hBound : 2 * d ≤ a - b) :
    pairEnergy (a - d) (b + d) + 2 * d * ((a - b) - 2 * d) + 2 * d * d = pairEnergy a b :=
  Abstract.sq_shift_identity a b d hBound

theorem lyapunov_arbitrary_transfer_descent {a b d : Nat} (hd_pos : 0 < d)
    (hd_bound : 2 * d ≤ a - b) :
    pairEnergy (a - d) (b + d) < pairEnergy a b :=
  Abstract.sq_shift_lt hd_pos hd_bound

theorem lyapunov_strict_descent {a b : Nat} (hGap : b + 2 ≤ a) :
    let δ := optimalDelta a b
    pairEnergy (a - δ) (b + δ) < pairEnergy a b :=
  Abstract.sq_shift_lt (by unfold optimalDelta; omega) (Nat.mul_div_le (a - b) 2)

theorem dignity_floor_preserved {a b f_min : Nat} (ha : f_min ≤ a) (hb : f_min ≤ b) :
    let δ := optimalDelta a b
    f_min ≤ a - δ ∧ f_min ≤ b + δ := by
  dsimp [optimalDelta]
  exact ⟨by omega, by omega⟩

/-- Mutual Defect is also a (weak) symmetric equilibrium: switching to Care against a
    defector pays `0` either way. -/
theorem defect_defect_nash {α : Type u} [OrderedTruncMonoid α] (B S P : α) :
    payoff .Care .Defect B S P ≤ payoff .Defect .Defect B S P :=
  OrderedCommMonoid.le_refl 0

-- ------------------------------------------------------------------------------
-- Strict equilibria
-- ------------------------------------------------------------------------------

/-- `<` is irreflexive in any truncated ordered monoid (from `lt_iff_le_not_le`). -/
theorem OrderedTruncMonoid.lt_irrefl {α : Type u} [OrderedTruncMonoid α] (a : α) : ¬a < a :=
  fun h => ((OrderedTruncMonoid.lt_iff_le_not_le a a).1 h).2 (OrderedCommMonoid.le_refl a)

/-- Truncated ordered monoid in which a positive base strictly loses when the penalty exceeds
    the surplus. -/
class StrictTruncMonoid (α : Type u) extends OrderedTruncMonoid α where
  sub_lt_self_of_lt : ∀ {b s p : α}, 0 < b → s < p → (b + s) - p < b

instance : StrictTruncMonoid Nat where
  sub_lt_self_of_lt := fun _ _ => by omega

/-- `s` is a strict symmetric equilibrium: every other reply to `s` pays strictly less. -/
def IsStrictSymmetricNash {α : Type u} [OrderedTruncMonoid α] (B S P : α) (s : Strategy) :
    Prop :=
  ∀ s', s' ≠ s → payoff s' s B S P < payoff s s B S P

/-- With positive benefit and penalty strictly above surplus, mutual Care is strict. -/
theorem care_strict_nash {α : Type u} [StrictTruncMonoid α] {B S P : α}
    (hB : 0 < B) (hSP : S < P) : IsStrictSymmetricNash B S P .Care := by
  intro s' hs'
  cases s'
  · exact absurd rfl hs'
  · exact StrictTruncMonoid.sub_lt_self_of_lt hB hSP

/-- Mutual Defect is never strict. -/
theorem defect_not_strict_nash {α : Type u} [OrderedTruncMonoid α] (B S P : α) :
    ¬IsStrictSymmetricNash B S P .Defect :=
  fun h => OrderedTruncMonoid.lt_irrefl _ (h .Care (by decide))

/-- Mutual Care is the unique strict symmetric equilibrium. -/
theorem strict_nash_iff_care {α : Type u} [StrictTruncMonoid α] {B S P : α}
    (hB : 0 < B) (hSP : S < P) (s : Strategy) :
    IsStrictSymmetricNash B S P s ↔ s = .Care := by
  constructor
  · intro h
    cases s
    · rfl
    · exact absurd h (defect_not_strict_nash B S P)
  · intro h
    rw [h]
    exact care_strict_nash hB hSP

-- ------------------------------------------------------------------------------
-- Repeated game against grim trigger (natural-number payoffs)
-- ------------------------------------------------------------------------------

theorem iteratedPayoff_append (xs ys : List (Strategy × Strategy)) (B S P : Nat) :
    iteratedPayoff (xs ++ ys) B S P = iteratedPayoff xs B S P + iteratedPayoff ys B S P := by
  unfold iteratedPayoff
  rw [List.map_append, foldSum_append]

theorem iteratedPayoff_replicate (k : Nat) (p : Strategy × Strategy) (B S P : Nat) :
    iteratedPayoff (List.replicate k p) B S P = k * payoff p.1 p.2 B S P := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih =>
      unfold iteratedPayoff at ih ⊢
      rw [List.replicate_succ, List.map_cons, foldSum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Row player cares for `t` rounds, defects once, then (punished by grim trigger) both
    defect for the remaining `r` rounds. The horizon is `t + 1 + r` rounds. -/
def grimDeviation (t r : Nat) : List (Strategy × Strategy) :=
  List.replicate t (.Care, .Care) ++ ((.Defect, .Care) :: List.replicate r (.Defect, .Defect))

theorem grimDeviation_payoff (t r B S P : Nat) :
    iteratedPayoff (grimDeviation t r) B S P = t * B + ((B + S) - P) := by
  unfold grimDeviation
  rw [iteratedPayoff_append, iteratedPayoff_replicate]
  show t * B + iteratedPayoff ((.Defect, .Care) :: List.replicate r (.Defect, .Defect)) B S P = _
  unfold iteratedPayoff
  rw [List.map_cons, foldSum_cons, ← iteratedPayoff, iteratedPayoff_replicate]
  show t * B + ((B + S - P) + r * 0) = t * B + (B + S - P)
  rw [Nat.mul_zero, Nat.add_zero]

theorem alwaysCare_payoff (n B S P : Nat) :
    iteratedPayoff (List.replicate n (.Care, .Care)) B S P = n * B :=
  iteratedPayoff_replicate n _ B S P

/-- Defecting with `r` rounds still to play is unprofitable when `S ≤ P + r·B`. -/
theorem grim_deviation_unprofitable {t r B S P : Nat} (h : S ≤ P + r * B) :
    iteratedPayoff (grimDeviation t r) B S P ≤
      iteratedPayoff (List.replicate (t + 1 + r) (.Care, .Care)) B S P := by
  rw [grimDeviation_payoff, alwaysCare_payoff, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- ... and strictly profitable when `P + r·B < S`, so the condition is exact. -/
theorem grim_deviation_profitable {t r B S P : Nat} (h : P + r * B < S) :
    iteratedPayoff (List.replicate (t + 1 + r) (.Care, .Care)) B S P <
      iteratedPayoff (grimDeviation t r) B S P := by
  rw [grimDeviation_payoff, alwaysCare_payoff, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

end CosmicCovenant
