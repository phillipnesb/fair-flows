/-! # The sandpile settles one way

This page holds the claims and nothing else: what a pile, a topple and a legal run are, and then five sentences. The
proofs are in the library. `lake comparator` checks that they prove exactly these sentences, about exactly these
definitions, using only the axioms listed in `Review/Sandpile/comparator.json`.

Nothing here is new mathematics. The model is by Bak, Tang and Wiesenfeld (1987). That the order of topples does not
matter goes back to Dhar (1990) and to Björner, Lovász and Shor (1991). Least action, against illegal topples too, is
Lemma 1.1 of Gabrielov (1994) and, on the infinite grid, Lemma 2.3 of Fey, Levine and Peres (2010). The burning test is
Dhar's (1990), who showed that recurrent piles pass it; that the piles which pass are recurrent was shown by Majumdar and
Dhar (1992). We have not opened the papers of 1987, 1990, 1991 and 1992 and go by what others say of them. Bou-Rabee's
`laplacian-growth-lean` (Lean 4 with Mathlib) has machine-checked proofs for wide classes of directed graphs. -/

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

/-! ## The five claims -/

/-- 1. It always settles: some legal run ends in a stable pile. -/
theorem it_settles (N : Nat) (z : Pile) : ∃ t, Legal N t z ∧ Stable N (run N t z) := sorry

/-- 2. How long it can take: with `G` grains, no legal run has more than `G (N + 1)² / 8` topples. -/
theorem how_long (N : Nat) (t : List (Nat × Nat)) (z : Pile) (h : Legal N t z) :
    8 * t.length ≤ grains N z * (N + 1) ^ 2 := sorry

/-- 3. It settles one way: two legal runs that settle the pile topple each cell equally often and end alike. -/
theorem one_way (N : Nat) (z : Pile) (s t : List (Nat × Nat))
    (hs : Legal N s z) (hss : Stable N (run N s z)) (ht : Legal N t z) (hts : Stable N (run N t z)) :
    (∀ p, s.count p = t.count p) ∧ run N s z = run N t z := sorry

/-- 4. Least action: a legal run topples no cell more often than any list of topples that leaves fewer than four grains
on every cell, even if those topples are illegal and cells go into debt. -/
theorem least_action (N : Nat) (z : Pile) (s t : List (Nat × Nat)) (hs : Legal N s z)
    (ht : ∀ r c, OnGrid N r c → forceRun N t (fun i j => (z i j : Int)) r c < 4) :
    ∀ p, s.count p ≤ t.count p := sorry

/-- 5. Dhar's burning test: put one more grain on the pile for each side of a cell that lies on the edge, and let it
settle. A stable pile comes back unchanged exactly when it is recurrent. -/
theorem burning_test (N : Nat) (z : Pile) (hz : Stable N z) (hoff : ∀ r c, ¬ OnGrid N r c → z r c = 0) :
    SettlesTo N (edgeGrains N z) z ↔ Recurrent N z := sorry

end Sandpile
