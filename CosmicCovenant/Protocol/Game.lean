import CosmicCovenant.Algebra
import CosmicCovenant.Abstract.Quadratic

/-!
# A two-player game, and the energy of a pair

Each of two players chooses Care or Defect. If both care, each gets `B`. Who defects against a carer
gets `(B + S) - P`, cut off at `0`: `S` is the gain from defecting and `P` the penalty. In every other
case a player gets `0`.

Being let down costs nothing in this table: a carer whose partner defects gets `0`, as if both had
defected. Two things follow. Mutual Defect is always an equilibrium but never a strict one; and if
`S ≤ P`, Care pays at least as much as Defect whatever the other player does (at `S = P` the two pay
the same). If being let down cost something, as it does in a prisoner's dilemma, both would fail.

* **One round.** All the equilibria in pure strategies, for payoffs in `ℕ` with `0 < B` (`isNash_iff`);
  the only profile that can be a strict one is mutual Care, and it is one exactly when `0 < B` and
  `S < P` (`strict_nash_profile_iff`). Mixed strategies are not modelled.
* **Several rounds against grim trigger**, a partner who cares until I defect and defects ever after.
  A first defection with `r` rounds left pays exactly when `P + r·B < S`. But over a known number of
  rounds I can wait for the last one, so always caring is a best reply exactly when `S ≤ P`, as in one
  round (`care_best_reply_to_grim_iff`).
* **Care for the other's payoff.** If each counts the other's payoff `w` times for every `q` times
  their own, nobody gains by leaving mutual Care exactly when `q·S ≤ q·P + w·B` (`partial_care_exact`).

The results are known. The trigger strategy is named after Friedman (1971); that a known last round
undoes it is the end-game effect of finitely repeated games (see Luce and Raiffa 1957). The threshold
for care is condition (5.2) of Taylor and Nowak (2007), who also give one for repeated play against
tit-for-tat, (3.2). That care can weaken a threat (`care_forgives`) was observed by Bernheim and
Stark (1988).

The game is not connected to the sharing rule by any theorem in this library.
-/

universe u

namespace CosmicCovenant

open CosmicCovenant.Algebra

/-- The two moves. -/
inductive Strategy
  | Care
  | Defect
  deriving Repr, BEq, DecidableEq

/-- What I get in one round: `B` is the benefit of mutual Care, `S` the gain from defecting, `P` the
    penalty. -/
def payoff {α : Type u} [OrderedTruncMonoid α] (mine theirs : Strategy) (B S P : α) : α :=
  match mine, theirs with
  | .Care,   .Care   => B
  | .Care,   .Defect => 0
  | .Defect, .Care   => (B + S) - P
  | .Defect, .Defect => 0

/-! ### One round -/

/-- `(a, b)` is a Nash equilibrium: neither player gains by changing only their own move. -/
def IsNash {α : Type u} [OrderedTruncMonoid α] (B S P : α) (a b : Strategy) : Prop :=
  (∀ a', payoff a' b B S P ≤ payoff a b B S P) ∧ (∀ b', payoff b' a B S P ≤ payoff b a B S P)

/-- `(a, b)` is a strict Nash equilibrium: a player who changes only their own move loses. -/
def IsStrictNash {α : Type u} [OrderedTruncMonoid α] (B S P : α) (a b : Strategy) : Prop :=
  (∀ a', a' ≠ a → payoff a' b B S P < payoff a b B S P) ∧
    (∀ b', b' ≠ b → payoff b' a B S P < payoff b a B S P)

theorem care_payoff_ge {α : Type u} [OrderedTruncMonoid α] {B S P : α} (h : S ≤ P)
    (theirs : Strategy) : payoff .Defect theirs B S P ≤ payoff .Care theirs B S P := by
  cases theirs
  · exact OrderedTruncMonoid.sub_le_self_of_le h
  · exact OrderedCommMonoid.le_refl 0

/-- If the penalty covers the gain, `S ≤ P`, mutual Care is a Nash equilibrium. -/
theorem care_nash_equilibrium {α : Type u} [OrderedTruncMonoid α] {B S P : α} (h : S ≤ P) :
    IsNash B S P .Care .Care := by
  have hd : ∀ a', payoff a' .Care B S P ≤ payoff .Care .Care B S P := by
    intro a'; cases a'
    · exact OrderedCommMonoid.le_refl _
    · exact care_payoff_ge h .Care
  exact ⟨hd, hd⟩

theorem care_care_isNash_iff (B S P : Nat) : IsNash B S P .Care .Care ↔ S ≤ P := by
  constructor
  · intro ⟨h, _⟩
    have h1 : (B + S) - P ≤ B := h .Defect
    omega
  · exact care_nash_equilibrium

/-- **All equilibria in pure strategies**, for payoffs in `ℕ` with `0 < B`: mutual Defect
    always, mutual Care exactly when `S ≤ P`, and one of each exactly when `P ≤ S`. -/
theorem isNash_iff (B S P : Nat) (hB : 0 < B) (a b : Strategy) :
    IsNash B S P a b ↔
      (a = .Care ∧ b = .Care ∧ S ≤ P) ∨ (a = .Defect ∧ b = .Defect) ∨ (a ≠ b ∧ P ≤ S) := by
  cases a <;> cases b
  · constructor
    · intro h; exact Or.inl ⟨rfl, rfl, (care_care_isNash_iff B S P).1 h⟩
    · intro h
      rcases h with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact (care_care_isNash_iff B S P).2 h
      · exact nomatch h
      · exact absurd rfl h
  · constructor
    · intro ⟨_, h⟩
      have h1 : B ≤ (B + S) - P := h .Care
      exact Or.inr (Or.inr ⟨by decide, by omega⟩)
    · intro h
      rcases h with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact nomatch h
      · exact nomatch h
      · refine ⟨fun a' => ?_, fun b' => ?_⟩
        · cases a' <;> exact Nat.le_refl 0
        · cases b'
          · show B ≤ (B + S) - P; omega
          · exact Nat.le_refl _
  · constructor
    · intro ⟨h, _⟩
      have h1 : B ≤ (B + S) - P := h .Care
      exact Or.inr (Or.inr ⟨by decide, by omega⟩)
    · intro h
      rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact nomatch h
      · exact nomatch h
      · refine ⟨fun a' => ?_, fun b' => ?_⟩
        · cases a'
          · show B ≤ (B + S) - P; omega
          · exact Nat.le_refl _
        · cases b' <;> exact Nat.le_refl 0
  · constructor
    · intro _; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro _
      exact ⟨fun a' => by cases a' <;> exact Nat.le_refl 0,
             fun b' => by cases b' <;> exact Nat.le_refl 0⟩

/-- **Strict equilibria**, for payoffs in `ℕ`: a profile is one exactly when it is mutual Care, with
    `0 < B` and `S < P`. -/
theorem strict_nash_profile_iff (B S P : Nat) (a b : Strategy) :
    IsStrictNash B S P a b ↔ (a = .Care ∧ b = .Care) ∧ 0 < B ∧ S < P := by
  constructor
  · intro ⟨h1, h2⟩
    cases a <;> cases b
    · have h : (B + S) - P < B := h1 .Defect (by decide)
      exact ⟨⟨rfl, rfl⟩, by omega, by omega⟩
    · exact absurd (h1 .Defect (by decide)) (Nat.lt_irrefl 0)
    · exact absurd (h2 .Defect (by decide)) (Nat.lt_irrefl 0)
    · exact absurd (h1 .Care (by decide)) (Nat.lt_irrefl 0)
  · intro ⟨⟨ha, hb⟩, hB, hSP⟩
    subst ha; subst hb
    have hd : ∀ a', a' ≠ .Care → payoff a' .Care B S P < payoff .Care .Care B S P := by
      intro a' ha'
      cases a'
      · exact absurd rfl ha'
      · show (B + S) - P < B
        omega
    exact ⟨hd, hd⟩

/-- **Mutual Care is Pareto optimal** if `0 < B`, whatever `S` and `P` are: if both players get at
    least what mutual Care gives them, the outcome is mutual Care. -/
theorem care_care_pareto {α : Type u} [OrderedTruncMonoid α] {B S P : α} (hB : 0 < B)
    (a b : Strategy) (h1 : payoff .Care .Care B S P ≤ payoff a b B S P)
    (h2 : payoff .Care .Care B S P ≤ payoff b a B S P) : a = .Care ∧ b = .Care := by
  have hn : ¬ (B ≤ (0 : α)) := ((OrderedTruncMonoid.lt_iff_le_not_le _ _).1 hB).2
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  · exact absurd h1 hn
  · exact absurd h2 hn
  · exact absurd h1 hn

/-! ### Several rounds -/

/-- The sum of my payoffs over the rounds. -/
def iteratedPayoff {α : Type u} [OrderedTruncMonoid α]
    (hist : List (Strategy × Strategy)) (B S P : α) : α :=
  foldSum (hist.map (fun p => payoff p.1 p.2 B S P))

/-- If `S ≤ P`, then against moves fixed in advance no sequence of my own moves earns more than
    always caring. The other player does not react to what I do. -/
theorem iterated_any_moves_le {α : Type u} [OrderedTruncMonoid α] {B S P : α} (h : S ≤ P)
    (hist : List (Strategy × Strategy)) :
    iteratedPayoff hist B S P ≤ iteratedPayoff (hist.map (fun p => (.Care, p.2))) B S P := by
  unfold iteratedPayoff
  rw [List.map_map]
  apply foldSum_pointwise_le
  intro ⟨mine, theirs⟩ _
  cases mine
  · exact OrderedCommMonoid.le_refl _
  · exact care_payoff_ge h theirs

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

/-- I care for `t` rounds and defect in the next; then both defect for the last `r` rounds. -/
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

/-- A first defection with `r` rounds left does not pay if `S ≤ P + r·B` ... -/
theorem grim_deviation_unprofitable {t r B S P : Nat} (h : S ≤ P + r * B) :
    iteratedPayoff (grimDeviation t r) B S P ≤
      iteratedPayoff (List.replicate (t + 1 + r) (.Care, .Care)) B S P := by
  rw [grimDeviation_payoff, alwaysCare_payoff, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- ... and it pays if `P + r·B < S`. -/
theorem grim_deviation_profitable {t r B S P : Nat} (h : P + r * B < S) :
    iteratedPayoff (List.replicate (t + 1 + r) (.Care, .Care)) B S P <
      iteratedPayoff (grimDeviation t r) B S P := by
  rw [grimDeviation_payoff, alwaysCare_payoff, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- The rounds that result when I play `ms` against grim trigger. The flag says whether I have
    already defected; from the round after my first Defect on, the other player defects. -/
def againstGrim : Bool → List Strategy → List (Strategy × Strategy)
  | _, [] => []
  | true, m :: ms => (m, .Defect) :: againstGrim true ms
  | false, .Care :: ms => (.Care, .Care) :: againstGrim false ms
  | false, .Defect :: ms => (.Defect, .Care) :: againstGrim true ms

theorem againstGrim_true_defect : ∀ r,
    againstGrim true (List.replicate r .Defect) = List.replicate r (.Defect, .Defect)
  | 0 => rfl
  | r + 1 => by
      show (Strategy.Defect, Strategy.Defect) :: againstGrim true (List.replicate r .Defect) = _
      rw [againstGrim_true_defect r]; rfl

/-- `grimDeviation t r` is what happens when I play `t` Cares and then `r + 1` Defects against grim
    trigger. -/
theorem againstGrim_eq_grimDeviation (r : Nat) : ∀ t,
    againstGrim false (List.replicate t .Care ++ .Defect :: List.replicate r .Defect) =
      grimDeviation t r
  | 0 => by
      show (Strategy.Defect, Strategy.Care) :: againstGrim true (List.replicate r .Defect) = _
      rw [againstGrim_true_defect r]; rfl
  | t + 1 => by
      show (Strategy.Care, Strategy.Care) ::
        againstGrim false (List.replicate t .Care ++ .Defect :: List.replicate r .Defect) = _
      rw [againstGrim_eq_grimDeviation r t]; rfl

theorem payoff_cons (p : Strategy × Strategy) (h : List (Strategy × Strategy)) (B S P : Nat) :
    iteratedPayoff (p :: h) B S P = payoff p.1 p.2 B S P + iteratedPayoff h B S P := by
  unfold iteratedPayoff
  rw [List.map_cons, foldSum_cons]

theorem againstGrim_true_payoff (B S P : Nat) : ∀ ms,
    iteratedPayoff (againstGrim true ms) B S P = 0
  | [] => rfl
  | m :: ms => by
      show iteratedPayoff ((m, .Defect) :: againstGrim true ms) B S P = 0
      rw [payoff_cons, againstGrim_true_payoff B S P ms]
      cases m <;> rfl

theorem againstGrim_le (B S P : Nat) (h : S ≤ P) : ∀ ms,
    iteratedPayoff (againstGrim false ms) B S P ≤ ms.length * B
  | [] => Nat.zero_le _
  | .Care :: ms => by
      show iteratedPayoff ((.Care, .Care) :: againstGrim false ms) B S P ≤ _
      have ih := againstGrim_le B S P h ms
      rw [payoff_cons, List.length_cons, Nat.succ_mul]
      show B + _ ≤ _
      omega
  | .Defect :: ms => by
      show iteratedPayoff ((.Defect, .Care) :: againstGrim true ms) B S P ≤ _
      rw [payoff_cons, againstGrim_true_payoff, List.length_cons, Nat.succ_mul]
      show (B + S - P) + 0 ≤ _
      omega

/-- **Best reply to grim trigger.** Over a known number `n + 1` of rounds, no sequence of moves earns
    more than always caring exactly when `S ≤ P`, the same condition as in one round. The term `r·B`
    does not help, because I can wait for the last round. -/
theorem care_best_reply_to_grim_iff (n B S P : Nat) :
    (∀ ms : List Strategy, ms.length = n + 1 →
      iteratedPayoff (againstGrim false ms) B S P ≤
        iteratedPayoff (List.replicate (n + 1) (.Care, .Care)) B S P) ↔ S ≤ P := by
  constructor
  · intro h
    have h1 := h (List.replicate n .Care ++ .Defect :: List.replicate 0 .Defect)
      (by rw [List.length_append, List.length_replicate]; rfl)
    rw [againstGrim_eq_grimDeviation, grimDeviation_payoff, alwaysCare_payoff, Nat.succ_mul] at h1
    omega
  · intro h ms hms
    rw [alwaysCare_payoff, ← hms]
    exact againstGrim_le B S P h ms

/-! ### Care for the other's payoff -/

/-- What a round is worth to me if I count my own payoff `q` times and the other's `w` times. -/
def caring (q w : Nat) (mine theirs : Strategy) (B S P : Nat) : Nat :=
  q * payoff mine theirs B S P + w * payoff theirs mine B S P

/-- **Some care.** If I count my own payoff `q` times and the other's `w` times, defecting against a
    carer is worth no more to me than mutual Care exactly when `q·S ≤ q·P + w·B`. -/
theorem partial_care_exact (q w B S P : Nat) :
    caring q w .Defect .Care B S P ≤ caring q w .Care .Care B S P ↔ q * S ≤ q * P + w * B := by
  show q * (B + S - P) + w * 0 ≤ q * B + w * B ↔ q * S ≤ q * P + w * B
  rw [Nat.mul_zero, Nat.add_zero]
  cases Nat.le_total P (B + S) with
  | inl hP =>
    let ⟨d, hd⟩ := Nat.le.dest hP
    have e1 : B + S - P = d := by omega
    have e2 : q * P + q * d = q * B + q * S := by rw [← Nat.mul_add, ← Nat.mul_add, hd]
    rw [e1]
    constructor <;> intro h <;> omega
  | inr hP =>
    have e1 : B + S - P = 0 := by omega
    have e2 : q * S ≤ q * P := Nat.mul_le_mul_left q (by omega)
    rw [e1, Nat.mul_zero]
    constructor <;> intro _ <;> omega

/-- If I count the other's payoff at all, and defecting against a carer pays anything (`P < B + S`),
    then against a defector Care is worth more to me than Defect in that round. So "I will never care
    again" is not a threat I would want to carry out. -/
theorem care_forgives (q w B S P : Nat) (hw : 0 < w) (h : P < B + S) :
    caring q w .Defect .Defect B S P < caring q w .Care .Defect B S P := by
  show q * 0 + w * 0 < q * 0 + w * (B + S - P)
  rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_add]
  exact Nat.mul_pos hw (Nat.sub_pos_of_lt h)

/-! ### The energy of a pair -/

/-- The sum of squares of two amounts. -/
def pairEnergy (a b : Nat) : Nat := a * a + b * b

/-- Half the gap from `a` down to `b`, rounded down. It is `0` if `a ≤ b`. -/
def optimalDelta (a b : Nat) : Nat := (a - b) / 2

/-- A transfer of `d ≤ a` lowers the sum of squares exactly when it is positive and smaller than the
    gap. Such transfers are the Pigou-Dalton transfers of economics (Dalton 1920). -/
theorem pairEnergy_lt_iff (a b d : Nat) (hd : d ≤ a) :
    pairEnergy (a - d) (b + d) < pairEnergy a b ↔ 0 < d ∧ b + d < a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h1 : d + r - d = r := by omega
  unfold pairEnergy
  rw [h1]
  have key : (d + r) * (d + r) + b * b + (d * b + d * b + d * d) + 0 =
      r * r + (b + d) * (b + d) + (d * r + d * r + d * d) - d * d + d * d := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm r d, Nat.mul_comm b d]
    omega
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      simp only [Nat.zero_add, Nat.add_zero] at h
      exact absurd h (Nat.lt_irrefl _)
    · refine ⟨h0, ?_⟩
      rcases Nat.lt_or_ge b r with hbr | hbr
      · omega
      · have := Nat.mul_le_mul_left d hbr
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm r d, Nat.mul_comm b d] at h
        omega
  · intro ⟨h0, h2⟩
    have hbr : b + 1 ≤ r := by omega
    have := Nat.mul_le_mul_left d hbr
    simp only [Nat.mul_add, Nat.mul_one] at this
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm r d, Nat.mul_comm b d]
    omega

private theorem optimalDelta_optimal_of_le (a b d : Nat) (hd : d ≤ a) (hba : b ≤ a) :
    pairEnergy (a - optimalDelta a b) (b + optimalDelta a b) ≤ pairEnergy (a - d) (b + d) := by
  have hv1 : a - optimalDelta a b = (a + b) / 2 ∨ a - optimalDelta a b = (a + b) / 2 + 1 := by
    unfold optimalDelta; omega
  have hv2 : b + optimalDelta a b = (a + b) / 2 ∨ b + optimalDelta a b = (a + b) / 2 + 1 := by
    unfold optimalDelta; omega
  have e1 := Abstract.bracket_eq _ _ hv1
  have e2 := Abstract.bracket_eq _ _ hv2
  have l1 := Abstract.bracket_le ((a + b) / 2) (a - d)
  have l2 := Abstract.bracket_le ((a + b) / 2) (b + d)
  have hs : (2 * ((a + b) / 2) + 1) * (a - optimalDelta a b) +
      (2 * ((a + b) / 2) + 1) * (b + optimalDelta a b) =
      (2 * ((a + b) / 2) + 1) * (a - d) + (2 * ((a + b) / 2) + 1) * (b + d) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1
    unfold optimalDelta; omega
  unfold pairEnergy
  omega

/-- No transfer `d ≤ a` from `a` to `b` leaves a smaller sum of squares than half the gap, rounded
    down. -/
theorem optimalDelta_optimal (a b d : Nat) (hd : d ≤ a) :
    pairEnergy (a - optimalDelta a b) (b + optimalDelta a b) ≤ pairEnergy (a - d) (b + d) := by
  rcases Nat.le_total b a with h | h
  · exact optimalDelta_optimal_of_le a b d hd h
  · have h0 : optimalDelta a b = 0 := by unfold optimalDelta; omega
    rw [h0, Nat.sub_zero, Nat.add_zero]
    exact Nat.le_of_not_lt (fun hlt => by
      have := ((pairEnergy_lt_iff a b d hd).1 hlt).2
      omega)

end CosmicCovenant
