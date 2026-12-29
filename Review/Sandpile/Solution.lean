import CosmicCovenant.Applications.SandpileRecurrence

/-! The page `Challenge.lean` again, word for word, with the library's proofs in place of each `sorry`. -/

namespace L
export CosmicCovenant.Sandpile (runTopples Legal countSite sumRange totalGrains grain Chain stabilize edgeGrains ifP ifN
  stabilize_sound settles_to_stabilize legal_run_length_le stabilization_unique least_action_forced burning_iff_recurrent)
end L

namespace Sandpile

/-- The cell in row `r` and column `c` is on the grid. Rows and columns run from 1 to `N`. -/
def OnGrid (N r c : Nat) : Prop := (1 ≤ r ∧ r ≤ N) ∧ (1 ≤ c ∧ c ≤ N)

/-- The two cells share an edge. -/
def Next (r c i j : Nat) : Prop := (i = r ∧ (j + 1 = c ∨ c + 1 = j)) ∨ (j = c ∧ (i + 1 = r ∨ r + 1 = i))

instance (N r c : Nat) : Decidable (OnGrid N r c) := inferInstanceAs (Decidable (_ ∧ _))
instance (r c i j : Nat) : Decidable (Next r c i j) := inferInstanceAs (Decidable (_ ∨ _))

/-- A pile: how many grains lie on each cell. -/
abbrev Pile := Nat → Nat → Nat

/-- Every cell holds fewer than four grains. -/
def Stable (N : Nat) (z : Pile) : Prop := ∀ r c, OnGrid N r c → z r c < 4

/-- Cell `(r, c)` topples: it loses four grains, and each neighbour gains one. Grains sent off the grid are gone. -/
def topple (N r c : Nat) (z : Pile) : Pile := fun i j =>
  if ¬ OnGrid N i j then 0
  else if i = r ∧ j = c then z i j - 4
  else if Next r c i j then z i j + 1
  else z i j

/-- Topple the listed cells in order. -/
def run (N : Nat) : List (Nat × Nat) → Pile → Pile
  | [], z => z
  | (r, c) :: t, z => run N t (topple N r c z)

/-- Each listed cell is on the grid and holds at least four grains when its turn comes. -/
def Legal (N : Nat) : List (Nat × Nat) → Pile → Prop
  | [], _ => True
  | (r, c) :: t, z => OnGrid N r c ∧ 4 ≤ z r c ∧ Legal N t (topple N r c z)

/-- `f 1 + f 2 + … + f n`. -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum n f + f (n + 1)

/-- All the grains on the grid. -/
def grains (N : Nat) (z : Pile) : Nat := sum N fun r => sum N fun c => z r c

/-- A pile in which a cell may owe grains. -/
abbrev Debt := Nat → Nat → Int

/-- A topple that asks no questions: the cell loses four grains even if it does not have them. -/
def force (N r c : Nat) (z : Debt) : Debt := fun i j =>
  if ¬ OnGrid N i j then 0
  else if i = r ∧ j = c then z i j - 4
  else if Next r c i j then z i j + 1
  else z i j

/-- Force the listed topples in order. -/
def forceRun (N : Nat) : List (Nat × Nat) → Debt → Debt
  | [], z => z
  | (r, c) :: t, z => forceRun N t (force N r c z)

/-! ## Which piles come back? -/

/-- Some legal run leads from `z` to `w`, and `w` is stable. -/
def SettlesTo (N : Nat) (z w : Pile) : Prop := ∃ t, Legal N t z ∧ run N t z = w ∧ Stable N w

/-- One grain more on cell `(r, c)`. -/
def dropOn (r c : Nat) (z : Pile) : Pile := fun i j => if i = r ∧ j = c then z i j + 1 else z i j

/-- `b` can be reached from `a` by dropping grains on the grid one at a time and letting the pile settle after each. -/
inductive Reaches (N : Nat) : Pile → Pile → Prop
  | here (a : Pile) : Reaches N a a
  | drop {a a' b : Pile} {r c : Nat} (hin : OnGrid N r c) (settle : SettlesTo N (dropOn r c a) a')
      (rest : Reaches N a' b) : Reaches N a b

/-- The pile can come back from wherever it can go. -/
def Recurrent (N : Nat) (z : Pile) : Prop := ∀ b, Reaches N z b → Reaches N b z

/-- One more grain for each side of the cell that lies on the edge of the grid. -/
def edgeGrains (N : Nat) (z : Pile) : Pile := fun i j =>
  if OnGrid N i j then
    z i j + (if i = 1 then 1 else 0) + (if i = N then 1 else 0) + (if j = 1 then 1 else 0) + (if j = N then 1 else 0)
  else z i j

/-! ## Each word of the page means what the library means by it

`OnGrid`, `Next`, `Pile`, `Stable`, `topple`, `Debt` and `force` are written the same way on both sides, so there is
nothing to prove about them. -/

theorem run_eq (N : Nat) : ∀ (t : List (Nat × Nat)) (z : Pile), run N t z = L.runTopples N t z
  | [], _ => rfl
  | (r, c) :: t, z => run_eq N t (topple N r c z)

theorem forceRun_eq (N : Nat) : ∀ (t : List (Nat × Nat)) (z : Debt),
    forceRun N t z = CosmicCovenant.Sandpile.forceRun N t z
  | [], _ => rfl
  | (r, c) :: t, z => forceRun_eq N t (force N r c z)

theorem legal_iff (N : Nat) : ∀ (t : List (Nat × Nat)) (z : Pile), Legal N t z ↔ L.Legal N t z
  | [], _ => ⟨fun _ => True.intro, fun _ => True.intro⟩
  | (r, c) :: t, z => ⟨fun h => ⟨h.1, h.2.1, (legal_iff N t (topple N r c z)).1 h.2.2⟩,
      fun h => ⟨h.1, h.2.1, (legal_iff N t (topple N r c z)).2 h.2.2⟩⟩

theorem sum_eq (f : Nat → Nat) : ∀ n : Nat, sum n f = L.sumRange n f
  | 0 => rfl
  | n + 1 => congrArg (· + f (n + 1)) (sum_eq f n)

theorem grains_eq (N : Nat) (z : Pile) : grains N z = L.totalGrains N z :=
  (sum_eq _ N).trans (congrArg (L.sumRange N) (funext fun _ => sum_eq _ N))

theorem count_eq (i j : Nat) : ∀ t : List (Nat × Nat), t.count (i, j) = L.countSite t i j
  | [] => rfl
  | (r, c) :: t => by
    have h1 : (if ((r, c) == (i, j)) = true then 1 else 0) = (if i = r ∧ j = c then 1 else 0) := by
      show (if (decide (r = i) && decide (c = j)) = true then 1 else 0) = _
      by_cases hi : r = i
      · by_cases hj : c = j
        · rw [decide_eq_true hi, decide_eq_true hj]; exact (L.ifP ⟨hi.symm, hj.symm⟩).symm
        · rw [decide_eq_true hi, decide_eq_false hj]; exact (L.ifN (fun h => hj h.2.symm)).symm
      · rw [decide_eq_false hi]; exact (L.ifN (fun h => hi h.1.symm)).symm
    rw [List.count_cons, count_eq i j t, h1, Nat.add_comm]
    rfl

theorem settlesTo_iff (N : Nat) (z w : Pile) : SettlesTo N z w ↔ L.stabilize N z = w := by
  constructor
  · intro ⟨t, hl, hr, hs⟩
    rw [run_eq] at hr
    rw [← L.settles_to_stabilize N z t ((legal_iff N t z).1 hl) (by rw [hr]; exact hs), hr]
  · intro h
    obtain ⟨hl, hs⟩ := L.stabilize_sound N z
    exact ⟨_, (legal_iff N _ z).2 hl, (run_eq N _ z).trans h, h ▸ hs⟩

theorem dropOn_eq (r c : Nat) (z : Pile) : dropOn r c z = z + L.grain r c := by
  funext i j
  show (if i = r ∧ j = c then z i j + 1 else z i j) = z i j + (if i = r ∧ j = c then 1 else 0)
  by_cases h : i = r ∧ j = c
  · rw [L.ifP h, L.ifP h]
  · rw [L.ifN h, L.ifN h]; rfl

theorem reaches_iff (N : Nat) (a b : Pile) : Reaches N a b ↔ L.Chain N a b := by
  constructor
  · intro h
    induction h with
    | here a => exact .refl a
    | drop hin hs _ ih =>
      refine .drop hin ?_
      rw [← dropOn_eq, (settlesTo_iff N _ _).1 hs]
      exact ih
  · intro h
    induction h with
    | refl a => exact .here a
    | drop hin _ ih =>
      refine .drop hin ((settlesTo_iff N _ _).2 rfl) ?_
      rw [dropOn_eq]
      exact ih

theorem edge_eq (N : Nat) (z : Pile) : edgeGrains N z = z + L.edgeGrains N := by
  funext i j
  show (if OnGrid N i j then _ else _) = z i j + (if OnGrid N i j then _ else 0)
  by_cases h : OnGrid N i j
  · rw [L.ifP h, L.ifP h]; simp only [Nat.add_assoc]
  · rw [L.ifN h, L.ifN h]; rfl

/-! ## The five sentences, from the library's theorems -/

/-- 1. It always settles: some legal run ends in a stable pile. -/
theorem it_settles (N : Nat) (z : Pile) : ∃ t, Legal N t z ∧ Stable N (run N t z) := by
  obtain ⟨h, hs⟩ := L.stabilize_sound N z
  exact ⟨_, (legal_iff N _ z).2 h, by rw [run_eq]; exact hs⟩

/-- 2. How long it can take: with `G` grains, no legal run has more than `G (N + 1)² / 8` topples. -/
theorem how_long (N : Nat) (t : List (Nat × Nat)) (z : Pile) (h : Legal N t z) :
    8 * t.length ≤ grains N z * (N + 1) ^ 2 := by
  rw [grains_eq]
  exact L.legal_run_length_le ((legal_iff N t z).1 h)

/-- 3. It settles one way: two legal runs that settle the pile topple each cell equally often and end alike. -/
theorem one_way (N : Nat) (z : Pile) (s t : List (Nat × Nat))
    (hs : Legal N s z) (hss : Stable N (run N s z)) (ht : Legal N t z) (hts : Stable N (run N t z)) :
    (∀ p, s.count p = t.count p) ∧ run N s z = run N t z := by
  rw [run_eq] at hss hts
  have h := L.stabilization_unique N z s t ((legal_iff N s z).1 hs) hss ((legal_iff N t z).1 ht) hts
  refine ⟨fun p => ?_, by rw [run_eq, run_eq]; exact h.2⟩
  rw [count_eq, count_eq]
  exact h.1 p.1 p.2

/-- 4. Least action: a legal run topples no cell more often than any list of topples that leaves fewer than four grains
on every cell, even if those topples are illegal and cells go into debt. -/
theorem least_action (N : Nat) (z : Pile) (s t : List (Nat × Nat)) (hs : Legal N s z)
    (ht : ∀ r c, OnGrid N r c → forceRun N t (fun i j => (z i j : Int)) r c < 4) :
    ∀ p, s.count p ≤ t.count p := by
  intro p
  rw [count_eq, count_eq]
  rw [forceRun_eq] at ht
  exact L.least_action_forced ((legal_iff N s z).1 hs) ht p.1 p.2

/-- 5. Dhar's burning test: put one more grain on the pile for each side of a cell that lies on the edge, and let it
settle. A stable pile comes back unchanged exactly when it is recurrent. -/
theorem burning_test (N : Nat) (z : Pile) (hz : Stable N z) (hoff : ∀ r c, ¬ OnGrid N r c → z r c = 0) :
    SettlesTo N (edgeGrains N z) z ↔ Recurrent N z := by
  have h := L.burning_iff_recurrent (N := N) (z := z) hoff
  rw [settlesTo_iff, edge_eq]
  exact ⟨fun h1 b hb => (reaches_iff N b z).2 ((h.1 h1).2 b ((reaches_iff N z b).1 hb)),
    fun h1 => h.2 ⟨hz, fun b hb => (reaches_iff N b z).1 (h1 b ((reaches_iff N z b).2 hb))⟩⟩

end Sandpile
