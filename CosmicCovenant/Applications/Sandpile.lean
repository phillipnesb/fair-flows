/-!
# The sandpile on a square grid (Part X)

Grains of sand lie on the cells of an `N × N` grid. A cell that holds four grains or more may
topple: it loses four, and each of its neighbours on the grid gains one. Grains sent over the edge
are gone. A run is a list of cells that topple in that order. It is legal if each of them is on
the grid and holds at least four grains when its turn comes, and it settles the pile if it ends
with fewer than four grains on every cell.

For every `N` and every pile:

* **Every run ends.** From `G` grains, no legal run has more than `G (N + 1)² / 8` topples
  (`legal_run_length_le`). The reason is an equation, `potential_ledger`: each grain counts with a
  weight that depends on its cell, and every topple takes at least four from the total.
* **Grains are never made.** What a legal run leaves on the grid and what it sends over the edge
  add up to what was there (`grain_ledger`), so no cell ever holds more than the whole pile held at
  the start (`cell_le_start`).
* **Least action.** Choose a number of topples for each cell. If these topples, legal or not, would
  leave every cell with fewer than four grains, then no legal run topples any cell more often than
  the number chosen for it (`least_action`, and `least_action_forced` for a list of topples).
* **The pile settles one way.** Two legal runs that settle the same pile topple every cell equally
  often and end in the same pile (`stabilization_unique`).
* **A program settles it.** `stabilize N z` is stable and a legal run leads to it
  (`stabilize_sound`), so every legal run that settles `z` ends there (`settles_to_stabilize`).
  Grains may be added before or after settling (`stabilize_add`), and in any order (`drops_comm`).

`SandpileRecurrence.lean` goes on to the burning test. `Tests/SandpileTests.lean` has small
examples, and cases that show why some of the hypotheses are needed.

**Credits.** The mathematics is known. The model is by Bak, Tang and Wiesenfeld (Phys. Rev. Lett.
59, 381, 1987). That the order of topples does not matter goes back to Dhar (Phys. Rev. Lett. 64,
1613, 1990) and to Björner, Lovász and Shor (European J. Combin. 12, 283, 1991). Least action
against topples that need not be legal is Lemma 2.3 of Fey, Levine and Peres (2010,
arXiv:0901.3805) on the infinite grid, and Lemma 1.1 of Gabrielov ("Asymmetric Abelian avalanches
and sandpiles", preprint, 1994) for any finite set of sites. The bound on the length of a run uses
the argument of Proposition 4.8 of Holroyd, Levine, Mészáros, Peres, Propp and Wilson (2008,
arXiv:0801.3306), who credit the result to van den Heuvel (Combin. Probab. Comput. 10, 505, 2001):
every topple lowers a weighted count of the grains. Their weight is the expected time in which a
random walk reaches the sink; the weight here is a polynomial that is never smaller, so the
constant 1/8 is not sharp. Tardos (SIAM J. Discrete Math. 1, 397, 1988) had an earlier polynomial
bound, for a game without a sink.

Others have machine-checked proofs of the main facts, in greater generality. Bou-Rabee's
`laplacian-growth-lean` (github.com/nitromannitol/laplacian-growth-lean, Lean 4 with Mathlib, after
a textbook draft by Bou-Rabee, Levine and Peres) proves least action, against topples that need not
be legal, and that the order does not matter, for directed graphs with finite out-degrees; and,
where there is a global sink, the bound by hitting times. Mavani and Pflueger (2026,
arXiv:2606.16679, Lean 4 with Mathlib) formalized chip-firing on graphs up to the Riemann–Roch
theorem. The proofs here are for the square grid; they use no library beyond core Lean, and not the
axiom of choice.

Only square grids are treated here. The argument that a pile settles one way does not need a grid:
`SandpileGraph.lean` gives it for any graph. These files use nothing from Parts I to IX.
-/

namespace CosmicCovenant.Sandpile

/-! ## The grid, a pile, a topple -/

/-- The cell in row `r` and column `c` is on the grid. Rows and columns run from 1 to `N`. -/
def OnGrid (N r c : Nat) : Prop := (1 ≤ r ∧ r ≤ N) ∧ (1 ≤ c ∧ c ≤ N)

/-- The cells `(r, c)` and `(i, j)` share an edge. -/
def Next (r c i j : Nat) : Prop :=
  (i = r ∧ (j + 1 = c ∨ c + 1 = j)) ∨ (j = c ∧ (i + 1 = r ∨ r + 1 = i))

instance (N r c : Nat) : Decidable (OnGrid N r c) := inferInstanceAs (Decidable (_ ∧ _))
instance (r c i j : Nat) : Decidable (Next r c i j) := inferInstanceAs (Decidable (_ ∨ _))

/-- A pile: how many grains lie on each cell. -/
abbrev Pile := Nat → Nat → Nat

/-- One pile on top of another. -/
instance : Add Pile := ⟨fun x y r c => x r c + y r c⟩

/-- All the grains lie on the grid. -/
def AllOnGrid (N : Nat) (z : Pile) : Prop := ∀ r c, ¬ OnGrid N r c → z r c = 0

/-- Every cell of the grid holds fewer than four grains: the pile has settled. -/
def IsStable (N : Nat) (z : Pile) : Prop := ∀ r c, OnGrid N r c → z r c < 4

/-- Cell `(r, c)` topples: it loses four grains, and each neighbour on the grid gains one. Nothing
is kept off the grid. -/
def topple (N r c : Nat) (z : Pile) : Pile := fun i j =>
  if ¬ OnGrid N i j then 0
  else if i = r ∧ j = c then z i j - 4
  else if Next r c i j then z i j + 1
  else z i j

/-! ## Runs -/

/-- Topple the listed cells in order. -/
def runTopples (N : Nat) : List (Nat × Nat) → Pile → Pile
  | [], z => z
  | (r, c) :: t, z => runTopples N t (topple N r c z)

/-- Each listed cell is on the grid and holds at least four grains when its turn comes. -/
def Legal (N : Nat) : List (Nat × Nat) → Pile → Prop
  | [], _ => True
  | (r, c) :: t, z => OnGrid N r c ∧ 4 ≤ z r c ∧ Legal N t (topple N r c z)

/-- How often the cell `(i, j)` is listed. -/
def countSite : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (r, c) :: t, i, j => (if i = r ∧ j = c then 1 else 0) + countSite t i j

/-- The sum of `g` over the listed cells. -/
def sumAlong (g : Nat → Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (r, c) :: t => g r c + sumAlong g t

/-! ## The ledger of one cell

Everything below rests on one equation: a cell loses four grains each time it topples and gains one
each time a neighbour does. It is `topple_ledger` for one topple and `run_ledger` for a run. -/

/-- The pile with one grain, on the cell `(r, c)`. -/
def grain (r c : Nat) : Pile := fun i j => if i = r ∧ j = c then 1 else 0

/-- The sum of `u` over the four neighbours of `(i, j)`. -/
def nbrSum (u : Nat → Nat → Nat) (i j : Nat) : Nat :=
  u (i - 1) j + u (i + 1) j + u i (j - 1) + u i (j + 1)

/- `if_pos` and `if_neg` under names that are the same in every Lean version. -/
theorem ifP {p : Prop} [inst : Decidable p] {α : Sort _} {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hp hn

theorem ifN {p : Prop} [inst : Decidable p] {α : Sort _} {a b : α} (hn : ¬ p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp => exact absurd hp hn
  | isFalse _ => rfl

theorem nbrSum_add (u v : Pile) (i j : Nat) : nbrSum (u + v) i j = nbrSum u i j + nbrSum v i j := by
  show u (i - 1) j + v (i - 1) j + (u (i + 1) j + v (i + 1) j) + (u i (j - 1) + v i (j - 1)) +
    (u i (j + 1) + v i (j + 1)) = _
  simp only [nbrSum]; omega

theorem nbrSum_mul (k : Nat) (u : Pile) (i j : Nat) :
    nbrSum (fun a b => k * u a b) i j = k * nbrSum u i j := by
  simp only [nbrSum, Nat.mul_add]

theorem nbrSum_le {u v : Pile} (h : ∀ i j, u i j ≤ v i j) (i j : Nat) :
    nbrSum u i j ≤ nbrSum v i j :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _ _) (h _ _)) (h _ _)) (h _ _)

theorem nbrSum_grain (r c : Nat) {i j : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    nbrSum (grain r c) i j = if Next r c i j then 1 else 0 := by
  unfold nbrSum grain
  by_cases h : Next r c i j
  · rw [ifP h]
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · rw [ifN (fun e => by have := e.1; omega), ifN (fun e => by have := e.1; omega),
        ifN (fun e => by have := e.2; omega), ifP ⟨h1, h2⟩]
    · rw [ifN (fun e => by have := e.1; omega), ifN (fun e => by have := e.1; omega),
        ifP ⟨h1, by omega⟩, ifN (fun e => by have := e.2; omega)]
    · rw [ifN (fun e => by have := e.1; omega), ifP ⟨h2, h1⟩,
        ifN (fun e => by have := e.1; omega), ifN (fun e => by have := e.1; omega)]
    · rw [ifP ⟨by omega, h1⟩, ifN (fun e => by have := e.1; omega),
        ifN (fun e => by have := e.1; omega), ifN (fun e => by have := e.1; omega)]
  · rw [ifN h, ifN (fun e => h (Or.inr ⟨e.2, Or.inr (by have := e.1; omega)⟩)),
      ifN (fun e => h (Or.inr ⟨e.2, Or.inl e.1⟩)),
      ifN (fun e => h (Or.inl ⟨e.1, Or.inr (by have := e.2; omega)⟩)),
      ifN (fun e => h (Or.inl ⟨e.1, Or.inl e.2⟩))]

theorem not_next_self {r c i j : Nat} (h : i = r ∧ j = c) : ¬ Next r c i j := by
  rintro (⟨_, e | e⟩ | ⟨_, e | e⟩) <;> (have := h.1; have := h.2; omega)

theorem topple_ledger {N r c i j : Nat} {z : Pile} (h4 : 4 ≤ z r c) (hij : OnGrid N i j) :
    topple N r c z i j + 4 * grain r c i j = z i j + nbrSum (grain r c) i j := by
  rw [nbrSum_grain r c hij.1.1 hij.2.1]
  unfold topple grain
  rw [ifN (fun h : ¬ OnGrid N i j => h hij)]
  by_cases h : i = r ∧ j = c
  · have : 4 ≤ z i j := by rw [h.1, h.2]; exact h4
    rw [ifP h, ifP h, ifN (not_next_self h)]; omega
  · rw [ifN h, ifN h]
    by_cases hn : Next r c i j
    · rw [ifP hn, ifP hn]
    · rw [ifN hn, ifN hn]

/-- **The ledger of one cell.** What a cell holds after a legal run, plus four for each time it
toppled, is what it held before, plus one for each time a neighbour toppled. -/
theorem run_ledger {N i j : Nat} (hij : OnGrid N i j) :
    ∀ {t : List (Nat × Nat)} {z : Pile}, Legal N t z →
      runTopples N t z i j + 4 * countSite t i j = z i j + nbrSum (countSite t) i j
  | [], _, _ => rfl
  | (r, c) :: t, z, h => by
    have ih := run_ledger hij h.2.2
    have h1 := topple_ledger h.2.1 hij
    show runTopples N t (topple N r c z) i j + 4 * (grain r c i j + countSite t i j) =
      z i j + nbrSum (grain r c + countSite t) i j
    rw [nbrSum_add]; omega

theorem count_off_grid {N i j : Nat} (hij : ¬ OnGrid N i j) :
    ∀ {t : List (Nat × Nat)} {z : Pile}, Legal N t z → countSite t i j = 0
  | [], _, _ => rfl
  | (r, c) :: t, z, h => by
    show (if i = r ∧ j = c then 1 else 0) + countSite t i j = 0
    rw [count_off_grid hij h.2.2, ifN (fun e => hij (by rw [e.1, e.2]; exact h.1))]

/-! ## Sums over the grid -/

/-- `f 1 + f 2 + … + f n`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f (n + 1)

/-- The sum of `g` over the cells of the grid. -/
def gridSum (N : Nat) (g : Nat → Nat → Nat) : Nat :=
  sumRange N fun r => sumRange N fun c => g r c

/-- All the grains on the grid. -/
def totalGrains (N : Nat) (z : Pile) : Nat := gridSum N z

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun x => f x + g x) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange]; omega

theorem sumRange_congr {f g : Nat → Nat} : ∀ n : Nat, (∀ x, 1 ≤ x ∧ x ≤ n → f x = g x) →
    sumRange n f = sumRange n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun x hx => h x ⟨hx.1, Nat.le_succ_of_le hx.2⟩),
      h (n + 1) ⟨Nat.succ_le_succ (Nat.zero_le n), Nat.le_refl _⟩]

theorem sumRange_le_mul (K : Nat) {f g : Nat → Nat} : ∀ n : Nat,
    (∀ x, 1 ≤ x ∧ x ≤ n → f x ≤ K * g x) → sumRange n f ≤ K * sumRange n g
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    simp only [sumRange]
    rw [Nat.mul_add]
    exact Nat.add_le_add (sumRange_le_mul K n (fun x hx => h x ⟨hx.1, Nat.le_succ_of_le hx.2⟩))
      (h (n + 1) ⟨Nat.succ_le_succ (Nat.zero_le n), Nat.le_refl _⟩)

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange]; exact ih

theorem sumRange_single (k v : Nat) : ∀ n : Nat,
    sumRange n (fun x => if x = k then v else 0) = if 1 ≤ k ∧ k ≤ n then v else 0
  | 0 => (ifN (fun h => by have := h.1; have := h.2; omega)).symm
  | n + 1 => by
    simp only [sumRange]
    rw [sumRange_single k v n]
    by_cases h : n + 1 = k
    · rw [ifP h, ifN (fun e => by have := e.2; omega), ifP ⟨by omega, by omega⟩, Nat.zero_add]
    · rw [ifN h, Nat.add_zero]
      by_cases h1 : 1 ≤ k ∧ k ≤ n
      · rw [ifP h1, ifP ⟨h1.1, Nat.le_succ_of_le h1.2⟩]
      · rw [ifN h1, ifN (fun e => h1 ⟨e.1, Nat.le_of_lt_succ
          (Nat.lt_of_le_of_ne e.2 (fun e => h e.symm))⟩)]

theorem le_sumRange (f : Nat → Nat) {k : Nat} (h1 : 1 ≤ k) : ∀ {n : Nat}, k ≤ n → f k ≤ sumRange n f
  | 0, h => by omega
  | n + 1, h => by
    simp only [sumRange]
    rcases Nat.lt_or_ge n k with hk | hk
    · have : k = n + 1 := by omega
      rw [this]; exact Nat.le_add_left _ _
    · exact Nat.le_trans (le_sumRange f h1 hk) (Nat.le_add_right _ _)

theorem gridSum_add (N : Nat) (f g : Nat → Nat → Nat) :
    gridSum N (fun r c => f r c + g r c) = gridSum N f + gridSum N g := by
  unfold gridSum
  rw [← sumRange_add]
  exact sumRange_congr N (fun r _ => sumRange_add N _ _)

theorem gridSum_congr {N : Nat} {f g : Nat → Nat → Nat} (h : ∀ r c, OnGrid N r c → f r c = g r c) :
    gridSum N f = gridSum N g :=
  sumRange_congr N (fun r hr => sumRange_congr N (fun c hc => h r c ⟨hr, hc⟩))

theorem le_gridSum {N r c : Nat} (g : Nat → Nat → Nat) (h : OnGrid N r c) : g r c ≤ gridSum N g :=
  Nat.le_trans (le_sumRange (fun c => g r c) h.2.1 h.2.2)
    (le_sumRange (fun r => sumRange N fun c => g r c) h.1.1 h.1.2)

theorem gridSum_single (N r c v : Nat) :
    gridSum N (fun i j => if i = r ∧ j = c then v else 0) = if OnGrid N r c then v else 0 := by
  have e : ∀ i, sumRange N (fun j => if i = r ∧ j = c then v else 0) =
      if i = r then (if 1 ≤ c ∧ c ≤ N then v else 0) else 0 := by
    intro i
    by_cases hi : i = r
    · rw [ifP hi, ← sumRange_single c v N]
      refine sumRange_congr N (fun j _ => ?_)
      by_cases hj : j = c
      · rw [ifP hj, ifP ⟨hi, hj⟩]
      · rw [ifN hj, ifN (fun e => hj e.2)]
    · rw [ifN hi]
      exact (sumRange_congr N (fun j _ => ifN (fun e => hi e.1))).trans (sumRange_zero N)
  unfold gridSum
  rw [sumRange_congr N (fun i _ => e i), sumRange_single]
  by_cases hr : 1 ≤ r ∧ r ≤ N
  · rw [ifP hr]
    by_cases hc : 1 ≤ c ∧ c ≤ N
    · rw [ifP hc, ifP ⟨hr, hc⟩]
    · rw [ifN hc, ifN (fun e => hc e.2)]
  · rw [ifN hr, ifN (fun e => hr e.1)]

/-! ## Weights

Let each grain count with a weight `w` that depends on its cell. If four times the weight of every
cell is `d` more than the weights of its neighbours together, then a topple there takes `d` from
the total (`run_weighed`). The potential and the number of grains are the two cases used below. -/

theorem grain_comm (r c i j : Nat) : grain r c i j = grain i j r c := by
  unfold grain
  by_cases h : i = r ∧ j = c
  · rw [ifP h, ifP ⟨h.1.symm, h.2.symm⟩]
  · rw [ifN h, ifN (fun e => h ⟨e.1.symm, e.2.symm⟩)]

theorem nbrSum_grain_comm {r c i j : Nat} (hr : 1 ≤ r) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    nbrSum (grain r c) i j = nbrSum (grain i j) r c := by
  have key : ∀ a b x y : Nat, Next a b x y → Next x y a b := by
    rintro a b x y (⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩)
    · exact Or.inl ⟨h.symm, Or.inr h1⟩
    · exact Or.inl ⟨h.symm, Or.inl h1⟩
    · exact Or.inr ⟨h.symm, Or.inr h1⟩
    · exact Or.inr ⟨h.symm, Or.inl h1⟩
  rw [nbrSum_grain r c hi hj, nbrSum_grain i j hr hc]
  by_cases h : Next r c i j
  · rw [ifP h, ifP (key _ _ _ _ h)]
  · rw [ifN h, ifN (fun e => h (key _ _ _ _ e))]

theorem gridSum_pick {N : Nat} {w : Nat → Nat → Nat} (hw : AllOnGrid N w) (a b : Nat) :
    gridSum N (fun i j => w i j * grain i j a b) = w a b := by
  have e : gridSum N (fun i j => w i j * grain i j a b) =
      gridSum N (fun i j => if i = a ∧ j = b then w a b else 0) := gridSum_congr (fun i j _ => by
    unfold grain
    by_cases h : i = a ∧ j = b
    · rw [ifP h, ifP ⟨h.1.symm, h.2.symm⟩, h.1, h.2, Nat.mul_one]
    · rw [ifN h, ifN (fun e => h ⟨e.1.symm, e.2.symm⟩), Nat.mul_zero])
  rw [e, gridSum_single]
  by_cases h : OnGrid N a b
  · rw [ifP h]
  · rw [ifN h, hw a b h]

theorem topple_weighed {N r c : Nat} {z : Pile} {w : Nat → Nat → Nat} (hw : AllOnGrid N w)
    (hrc : OnGrid N r c) (h4 : 4 ≤ z r c) :
    gridSum N (fun i j => w i j * topple N r c z i j) + 4 * w r c =
      gridSum N (fun i j => w i j * z i j) + nbrSum w r c := by
  have e : gridSum N (fun i j => w i j * topple N r c z i j + 4 * w i j * grain i j r c) =
      gridSum N (fun i j => w i j * z i j + (w i j * grain i j (r - 1) c +
        w i j * grain i j (r + 1) c + w i j * grain i j r (c - 1) + w i j * grain i j r (c + 1))) :=
    gridSum_congr (fun i j hij => by
      have h := congrArg (w i j * ·) (topple_ledger h4 hij)
      simp only [nbrSum_grain_comm hrc.1.1 hrc.2.1 hij.1.1 hij.2.1, grain_comm r c i j] at h
      rw [Nat.mul_comm 4 (w i j), Nat.mul_assoc, ← Nat.mul_add, h]
      simp only [nbrSum, Nat.mul_add])
  rw [gridSum_add, gridSum_add, gridSum_add, gridSum_add, gridSum_add] at e
  rw [gridSum_pick hw, gridSum_pick hw, gridSum_pick hw, gridSum_pick hw,
    gridSum_pick (w := fun i j => 4 * w i j) (fun i j h => congrArg (4 * ·) (hw i j h))] at e
  exact e

theorem run_weighed {N : Nat} {w d : Nat → Nat → Nat} (hw : AllOnGrid N w)
    (hd : ∀ r c, OnGrid N r c → 4 * w r c = nbrSum w r c + d r c) :
    ∀ {t : List (Nat × Nat)} {z : Pile}, Legal N t z →
      gridSum N (fun i j => w i j * runTopples N t z i j) + sumAlong d t =
        gridSum N (fun i j => w i j * z i j)
  | [], _, _ => rfl
  | (r, c) :: t, z, h => by
    have ih := run_weighed hw hd h.2.2
    have h1 := topple_weighed hw h.1 h.2.1
    have h2 := hd r c h.1
    simp only [runTopples, sumAlong]
    omega

/- The neighbours of a cell are on the grid or just outside it. -/
theorem nbrSum_onGrid {N r c : Nat} (g : Nat → Nat → Nat) (h : OnGrid N r c) :
    nbrSum (fun i j => if OnGrid N i j then g i j else 0) r c +
      ((if r = 1 then g 0 c else 0) + (if r = N then g (N + 1) c else 0) +
        (if c = 1 then g r 0 else 0) + (if c = N then g r (N + 1) else 0)) = nbrSum g r c := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e1 : (if OnGrid N (r - 1) c then g (r - 1) c else 0) + (if r = 1 then g 0 c else 0) =
      g (r - 1) c := by
    by_cases e : r = 1
    · rw [ifP e, ifN (fun k => by have := k.1.1; omega), Nat.zero_add, e]
    · rw [ifN e, ifP ⟨⟨by omega, by omega⟩, h3, h4⟩, Nat.add_zero]
  have e2 : (if OnGrid N (r + 1) c then g (r + 1) c else 0) + (if r = N then g (N + 1) c else 0) =
      g (r + 1) c := by
    by_cases e : r = N
    · rw [ifP e, ifN (fun k => by have := k.1.2; omega), Nat.zero_add, e]
    · rw [ifN e, ifP ⟨⟨by omega, by omega⟩, h3, h4⟩, Nat.add_zero]
  have e3 : (if OnGrid N r (c - 1) then g r (c - 1) else 0) + (if c = 1 then g r 0 else 0) =
      g r (c - 1) := by
    by_cases e : c = 1
    · rw [ifP e, ifN (fun k => by have := k.2.1; omega), Nat.zero_add, e]
    · rw [ifN e, ifP ⟨⟨h1, h2⟩, by omega, by omega⟩, Nat.add_zero]
  have e4 : (if OnGrid N r (c + 1) then g r (c + 1) else 0) + (if c = N then g r (N + 1) else 0) =
      g r (c + 1) := by
    by_cases e : c = N
    · rw [ifP e, ifN (fun k => by have := k.2.2; omega), Nat.zero_add, e]
    · rw [ifN e, ifP ⟨⟨h1, h2⟩, by omega, by omega⟩, Nat.add_zero]
  simp only [nbrSum]
  omega

/-! ## How long a run can be

The weight is chosen so that four times the weight of a cell is at least four more than the weights
of its neighbours together (`weight_eq`). So every topple lowers the potential by four or more. -/

/-- The weight of a cell: `r (N + 1 - r) + c (N + 1 - c)` on the grid, 0 off it. -/
def weight (N r c : Nat) : Nat := if OnGrid N r c then r * (N + 1 - r) + c * (N + 1 - c) else 0

/-- The potential of a pile: each grain counts with the weight of its cell. -/
def potential (N : Nat) (z : Pile) : Nat := gridSum N fun r c => weight N r c * z r c

/-- What a topple of `(r, c)` takes from the potential besides four; 0 away from the edge. This is
weight, not grains: `edgeGrains N r c` grains leave the grid. -/
def edgeDrop (N r c : Nat) : Nat :=
  (if r = 1 then c * (N + 1 - c) else 0) + (if r = N then c * (N + 1 - c) else 0) +
    (if c = 1 then r * (N + 1 - r) else 0) + (if c = N then r * (N + 1 - r) else 0)

theorem second_difference {N x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ N) :
    (x - 1) * (N + 1 - (x - 1)) + (x + 1) * (N + 1 - (x + 1)) + 2 = 2 * (x * (N + 1 - x)) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, N = a + 1 + b := ⟨N - (a + 1), by omega⟩
  have e0 : a + 1 + b + 1 - (a + 1) = b + 1 := by omega
  have e1 : a + 1 + b + 1 - (a + 1 - 1) = b + 2 := by omega
  have e2 : a + 1 + b + 1 - (a + 1 + 1) = b := by omega
  rw [e0, e1, e2, Nat.add_sub_cancel]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem weight_eq {N r c : Nat} (h : OnGrid N r c) :
    4 * weight N r c = nbrSum (weight N) r c + (4 + edgeDrop N r c) := by
  have e : weight N r c = r * (N + 1 - r) + c * (N + 1 - c) := ifP h
  have h1 := nbrSum_onGrid (fun r c => r * (N + 1 - r) + c * (N + 1 - c)) h
  have h2 := second_difference h.1.1 h.1.2
  have h3 := second_difference h.2.1 h.2.2
  simp only [Nat.zero_mul, Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h1
  have h4 : nbrSum (weight N) r c + edgeDrop N r c =
      nbrSum (fun r c => r * (N + 1 - r) + c * (N + 1 - c)) r c := h1
  simp only [nbrSum] at h4 ⊢
  omega

theorem sumAlong_four_add (g : Nat → Nat → Nat) : ∀ t : List (Nat × Nat),
    sumAlong (fun r c => 4 + g r c) t = 4 * t.length + sumAlong g t
  | [] => rfl
  | (r, c) :: t => by
    have := sumAlong_four_add g t
    simp only [sumAlong, List.length_cons]
    omega

/-- **The ledger of the potential.** What a legal run leaves of the potential, four for each topple
and the `edgeDrop` of each topple add up to the potential at the start. -/
theorem potential_ledger {N : Nat} {t : List (Nat × Nat)} {z : Pile} (h : Legal N t z) :
    potential N (runTopples N t z) + 4 * t.length + sumAlong (edgeDrop N) t = potential N z := by
  have h1 := run_weighed (w := weight N) (fun _ _ h => ifN h) (fun _ _ h => weight_eq h) h
  rw [sumAlong_four_add] at h1
  rw [Nat.add_assoc]
  exact h1

/-- A legal run has at most a quarter as many topples as the potential of the pile. -/
theorem length_le_potential {N : Nat} {t : List (Nat × Nat)} {z : Pile} (h : Legal N t z) :
    4 * t.length ≤ potential N z := by
  have := potential_ledger h
  omega

theorem four_mul_le_sq (a b : Nat) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have key : ∀ a d : Nat, 4 * (a * (a + d)) ≤ (a + (a + d)) ^ 2 := by
    intro a d
    have e : (a + (a + d)) ^ 2 = 4 * (a * a) + 4 * (a * d) + d * d := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]; omega
    rw [e, Nat.mul_add]; omega
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact key a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.mul_comm (b + d) b, Nat.add_comm (b + d) b]; exact key b d

theorem weight_le (N r c : Nat) : weight N r c ≤ (N + 1) ^ 2 / 2 := by
  by_cases h : OnGrid N r c
  · have e : weight N r c = r * (N + 1 - r) + c * (N + 1 - c) := ifP h
    have h1 := four_mul_le_sq r (N + 1 - r)
    have h2 := four_mul_le_sq c (N + 1 - c)
    have e1 : r + (N + 1 - r) = N + 1 := by have := h.1.2; omega
    have e2 : c + (N + 1 - c) = N + 1 := by have := h.2.2; omega
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have e : weight N r c = 0 := ifN h
    rw [e]; exact Nat.zero_le _

/-- **Every run ends.** From `G` grains, no legal run has more than `G (N + 1)² / 8` topples. -/
theorem legal_run_length_le {N : Nat} {t : List (Nat × Nat)} {z : Pile} (h : Legal N t z) :
    8 * t.length ≤ totalGrains N z * (N + 1) ^ 2 := by
  have h1 := length_le_potential h
  have h2 : potential N z ≤ (N + 1) ^ 2 / 2 * totalGrains N z :=
    sumRange_le_mul _ N fun r _ => sumRange_le_mul _ N fun c _ =>
      Nat.mul_le_mul_right (z r c) (weight_le N r c)
  have h3 : 2 * ((N + 1) ^ 2 / 2 * totalGrains N z) ≤ totalGrains N z * (N + 1) ^ 2 := by
    rw [← Nat.mul_assoc, Nat.mul_comm (totalGrains N z)]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  omega

/-! ## Grains are never made -/

/-- The pile with `k` grains on every cell of the grid. -/
def flat (N k : Nat) : Pile := fun r c => if OnGrid N r c then k else 0

/-- One grain for each side of a cell that lies on the edge of the grid. -/
def edgeGrains (N : Nat) : Pile := fun r c =>
  if OnGrid N r c then
    (if r = 1 then 1 else 0) + (if r = N then 1 else 0) +
      (if c = 1 then 1 else 0) + (if c = N then 1 else 0)
  else 0

theorem four_sides {N r c : Nat} (h : OnGrid N r c) :
    nbrSum (flat N 1) r c + edgeGrains N r c = 4 := by
  have e : edgeGrains N r c = _ := ifP h
  rw [e]
  exact nbrSum_onGrid (fun _ _ => 1) h

/-- **The ledger of grains.** What a legal run leaves on the grid and what it sends over the edge,
`edgeGrains N r c` for each topple of `(r, c)`, add up to the grains at the start. -/
theorem grain_ledger {N : Nat} {t : List (Nat × Nat)} {z : Pile} (h : Legal N t z) :
    totalGrains N (runTopples N t z) + sumAlong (edgeGrains N) t = totalGrains N z := by
  have h1 := run_weighed (w := flat N 1) (d := edgeGrains N) (fun _ _ h => ifN h)
    (fun r c h => by
      have e : flat N 1 r c = 1 := ifP h
      rw [four_sides h, e]) h
  have e : ∀ y : Pile, gridSum N (fun i j => flat N 1 i j * y i j) = totalGrains N y := fun y =>
    gridSum_congr (fun i j h => by
      have e : flat N 1 i j = 1 := ifP h
      rw [e, Nat.one_mul])
  rw [e, e] at h1
  exact h1

/-- During a legal run no cell ever holds more than the whole pile held at the start. -/
theorem cell_le_start {N r c : Nat} {t : List (Nat × Nat)} {z : Pile} (h : Legal N t z)
    (hrc : OnGrid N r c) : runTopples N t z r c ≤ totalGrains N z := by
  have h1 : runTopples N t z r c ≤ totalGrains N (runTopples N t z) := le_gridSum _ hrc
  have h2 := grain_ledger h
  omega

/-! ## The order of topples does not matter -/

theorem topple_off_grid {N i j : Nat} (hij : ¬ OnGrid N i j) (r c : Nat) (z : Pile) :
    topple N r c z i j = 0 := ifP hij

theorem run_off_grid {N i j : Nat} (hij : ¬ OnGrid N i j) :
    ∀ (t : List (Nat × Nat)) {z : Pile}, z i j = 0 → runTopples N t z i j = 0
  | [], _, h => h
  | (r, c) :: t, z, _ => run_off_grid hij t (topple_off_grid hij r c z)

theorem count_head (r c : Nat) (t : List (Nat × Nat)) :
    countSite ((r, c) :: t) r c = countSite t r c + 1 := by
  show (if r = r ∧ c = c then 1 else 0) + countSite t r c = countSite t r c + 1
  rw [ifP ⟨rfl, rfl⟩, Nat.add_comm]

/-- **Where a legal run ends depends only on how often each cell topples.** Two legal runs from the
same pile that topple every cell equally often end in the same pile. -/
theorem run_eq_of_count {N : Nat} {z : Pile} {s t : List (Nat × Nat)} (hs : Legal N s z)
    (ht : Legal N t z) (h : ∀ i j, countSite s i j = countSite t i j) :
    runTopples N s z = runTopples N t z := by
  funext i j
  by_cases hij : OnGrid N i j
  · have h1 := run_ledger hij hs
    have h2 := run_ledger hij ht
    have e : countSite s = countSite t := funext fun a => funext fun b => h a b
    rw [e] at h1
    omega
  · cases s with
    | nil =>
      cases t with
      | nil => rfl
      | cons p t =>
        exact absurd ((h p.1 p.2).trans (count_head p.1 p.2 t)).symm (Nat.succ_ne_zero _)
    | cons p s =>
      cases t with
      | nil => exact absurd ((count_head p.1 p.2 s).symm.trans (h p.1 p.2)) (Nat.succ_ne_zero _)
      | cons q t =>
        exact (run_off_grid hij s (topple_off_grid hij p.1 p.2 z)).trans
          (run_off_grid hij t (topple_off_grid hij q.1 q.2 z)).symm

/-- **Least action** (Gabrielov; Fey, Levine and Peres). Take any numbers `u`. If toppling each cell
`u i j` times would leave every cell with fewer than four grains, whether or not such topples are
legal, then no legal run topples any cell more than `u i j` times. -/
theorem least_action {N : Nat} {s : List (Nat × Nat)} {z : Pile} (hs : Legal N s z)
    {u : Nat → Nat → Nat} (hu : ∀ i j, OnGrid N i j → z i j + nbrSum u i j < 4 * u i j + 4)
    (i j : Nat) : countSite s i j ≤ u i j := by
  -- `p` counts the topples so far; a cell with `p = u` has fewer than four grains
  have key : ∀ (s : List (Nat × Nat)) (y p : Pile), Legal N s y →
      (∀ i j, OnGrid N i j → y i j + 4 * p i j = z i j + nbrSum p i j) → (∀ i j, p i j ≤ u i j) →
      p i j + countSite s i j ≤ u i j := by
    intro s
    induction s with
    | nil => exact fun _ _ _ _ hp => hp i j
    | cons v s ih =>
      obtain ⟨r, c⟩ := v
      intro y p hs hy hp
      have h1 : p r c < u r c := by
        have := hs.2.1
        have := hy r c hs.1
        have := hu r c hs.1
        have := nbrSum_le hp r c
        omega
      have h2 : grain r c i j + p i j + countSite s i j ≤ u i j :=
        ih (topple N r c y) (grain r c + p) hs.2.2
          (fun a b hab => by
            have := topple_ledger hs.2.1 hab
            have := hy a b hab
            show topple N r c y a b + 4 * (grain r c a b + p a b) = _
            rw [nbrSum_add]
            omega)
          (fun a b => by
            show (if a = r ∧ b = c then 1 else 0) + p a b ≤ u a b
            by_cases e : a = r ∧ b = c
            · rw [ifP e, e.1, e.2]; omega
            · rw [ifN e, Nat.zero_add]; exact hp a b)
      show p i j + (grain r c i j + countSite s i j) ≤ u i j
      omega
  have := key s z (fun _ _ => 0) hs (fun _ _ _ => rfl) (fun _ _ => Nat.zero_le _)
  omega

/-- **The pile settles one way.** Two legal runs that settle the same pile topple every cell
equally often and end in the same pile. -/
theorem stabilization_unique (N : Nat) (z : Pile) (s t : List (Nat × Nat))
    (hs : Legal N s z) (hss : IsStable N (runTopples N s z))
    (ht : Legal N t z) (hts : IsStable N (runTopples N t z)) :
    (∀ i j, countSite s i j = countSite t i j) ∧ runTopples N s z = runTopples N t z := by
  have bound : ∀ {t : List (Nat × Nat)}, Legal N t z → IsStable N (runTopples N t z) →
      ∀ i j, OnGrid N i j → z i j + nbrSum (countSite t) i j < 4 * countSite t i j + 4 :=
    fun ht hts i j hij => by
      have := run_ledger hij ht
      have := hts i j hij
      omega
  have h : ∀ i j, countSite s i j = countSite t i j := fun i j =>
    Nat.le_antisymm (least_action hs (bound ht hts) i j) (least_action ht (bound hs hss) i j)
  exact ⟨h, run_eq_of_count hs ht h⟩

/-! ## Topples that are not legal

Least action again, with a list of topples in place of the numbers `u`. A cell may topple before
it has four grains; it then owes some. -/

/-- A pile in which a cell may owe grains. -/
abbrev Debt := Nat → Nat → Int

/-- Cell `(r, c)` topples, whether or not it holds four grains. -/
def forceTopple (N r c : Nat) (z : Debt) : Debt := fun i j =>
  if ¬ OnGrid N i j then 0
  else if i = r ∧ j = c then z i j - 4
  else if Next r c i j then z i j + 1
  else z i j

/-- Force the listed topples in order. -/
def forceRun (N : Nat) : List (Nat × Nat) → Debt → Debt
  | [], z => z
  | (r, c) :: t, z => forceRun N t (forceTopple N r c z)

theorem force_ledger {N i j : Nat} (hij : OnGrid N i j) : ∀ (t : List (Nat × Nat)) (z : Debt),
    forceRun N t z i j + 4 * (countSite t i j : Int) = z i j + (nbrSum (countSite t) i j : Int)
  | [], _ => rfl
  | (r, c) :: t, z => by
    have ih := force_ledger hij t (forceTopple N r c z)
    have h1 : forceTopple N r c z i j + 4 * (grain r c i j : Int) =
        z i j + (nbrSum (grain r c) i j : Int) := by
      rw [nbrSum_grain r c hij.1.1 hij.2.1]
      unfold forceTopple grain
      rw [ifN (fun h : ¬ OnGrid N i j => h hij)]
      by_cases h : i = r ∧ j = c
      · rw [ifP h, ifP h, ifN (not_next_self h)]; omega
      · rw [ifN h, ifN h]
        by_cases hn : Next r c i j
        · rw [ifP hn, ifP hn]; omega
        · rw [ifN hn, ifN hn]; omega
    show forceRun N t (forceTopple N r c z) i j +
        4 * ((grain r c i j + countSite t i j : Nat) : Int) =
      z i j + (nbrSum (grain r c + countSite t) i j : Int)
    rw [nbrSum_add]
    omega

/-- **Least action, for lists of topples.** If forcing the topples listed in `t` would leave every
cell with fewer than four grains, then no legal run topples any cell more often than `t` does. -/
theorem least_action_forced {N : Nat} {z : Pile} {s t : List (Nat × Nat)} (hs : Legal N s z)
    (ht : ∀ i j, OnGrid N i j → forceRun N t (fun a b => (z a b : Int)) i j < 4) (i j : Nat) :
    countSite s i j ≤ countSite t i j :=
  least_action hs (fun a b hab => by
    have h1 : _ = (z a b : Int) + _ := force_ledger hab t (fun a b => (z a b : Int))
    have h2 := ht a b hab
    omega) i j

/-! ## A program that settles the pile -/

/-- The cells of the grid, row by row. -/
def allSites (N : Nat) : List (Nat × Nat) :=
  (List.range N).flatMap fun r => (List.range N).map fun c => (r + 1, c + 1)

/-- The first cell that holds four grains or more, if there is one. -/
def firstUnstable (N : Nat) (z : Pile) : Option (Nat × Nat) :=
  (allSites N).find? fun v => decide (OnGrid N v.1 v.2 ∧ 4 ≤ z v.1 v.2)

/-- Topple the first such cell again and again, at most `k` times: the list of these topples. -/
def settle (N : Nat) : Nat → Pile → List (Nat × Nat)
  | 0, _ => []
  | k + 1, z =>
    match firstUnstable N z with
    | none => []
    | some (r, c) => (r, c) :: settle N k (topple N r c z)

/-- The run of the program. A quarter of the potential is enough topples (`stabilize_sound`). -/
def settlingRun (N : Nat) (z : Pile) : List (Nat × Nat) := settle N (potential N z / 4) z

/-- The settled pile. -/
def stabilize (N : Nat) (z : Pile) : Pile := runTopples N (settlingRun N z) z

theorem mem_allSites {N r c : Nat} (h : OnGrid N r c) : (r, c) ∈ allSites N :=
  List.mem_flatMap.mpr ⟨r - 1, List.mem_range.mpr (by have := h.1; omega),
    List.mem_map.mpr ⟨c - 1, List.mem_range.mpr (by have := h.2; omega), by
      rw [Nat.sub_add_cancel h.1.1, Nat.sub_add_cancel h.2.1]⟩⟩

theorem firstUnstable_some {N r c : Nat} {z : Pile} (h : firstUnstable N z = some (r, c)) :
    OnGrid N r c ∧ 4 ≤ z r c := by
  have h1 := List.find?_some h
  exact of_decide_eq_true h1

theorem firstUnstable_none {N : Nat} {z : Pile} (h : firstUnstable N z = none) : IsStable N z := by
  intro r c hrc
  rcases Nat.lt_or_ge (z r c) 4 with h1 | h1
  · exact h1
  · exact absurd (decide_eq_true ⟨hrc, h1⟩) (List.find?_eq_none.mp h (r, c) (mem_allSites hrc))

theorem settle_legal (N : Nat) : ∀ (k : Nat) (z : Pile), Legal N (settle N k z) z
  | 0, _ => True.intro
  | k + 1, z => by
    unfold settle
    cases h : firstUnstable N z with
    | none => exact True.intro
    | some v =>
      obtain ⟨h1, h2⟩ := firstUnstable_some h
      exact ⟨h1, h2, settle_legal N k _⟩

theorem settle_stable (N : Nat) : ∀ (k : Nat) (z : Pile), potential N z ≤ 4 * k + 3 →
    IsStable N (runTopples N (settle N k z) z)
  | 0, z, hk => by
    cases h : firstUnstable N z with
    | none => exact firstUnstable_none h
    | some v =>
      obtain ⟨h1, h2⟩ := firstUnstable_some h
      have h3 : 4 * 1 ≤ potential N z :=
        length_le_potential (t := [(v.1, v.2)]) ⟨h1, h2, True.intro⟩
      exfalso; omega
  | k + 1, z, hk => by
    unfold settle
    cases h : firstUnstable N z with
    | none => exact firstUnstable_none h
    | some v =>
      obtain ⟨h1, h2⟩ := firstUnstable_some h
      have h3 : potential N (topple N v.1 v.2 z) + 4 * 1 + _ = potential N z :=
        potential_ledger (t := [(v.1, v.2)]) ⟨h1, h2, True.intro⟩
      exact settle_stable N k _ (by omega)

/-- **A program settles every pile.** Its run is legal and ends in a stable pile. -/
theorem stabilize_sound (N : Nat) (z : Pile) :
    Legal N (settlingRun N z) z ∧ IsStable N (stabilize N z) :=
  ⟨settle_legal N _ z, settle_stable N _ z (by omega)⟩

/-- Every legal run that settles the pile ends at `stabilize N z`. -/
theorem settles_to_stabilize (N : Nat) (z : Pile) (s : List (Nat × Nat))
    (hs : Legal N s z) (hss : IsStable N (runTopples N s z)) :
    runTopples N s z = stabilize N z :=
  (stabilization_unique N z s _ hs hss (stabilize_sound N z).1 (stabilize_sound N z).2).2

/-! ## Adding grains -/

theorem Pile.add_assoc (x y z : Pile) : x + y + z = x + (y + z) :=
  funext fun _ => funext fun _ => Nat.add_assoc _ _ _

theorem Pile.add_right_comm (x y z : Pile) : x + y + z = x + z + y :=
  funext fun _ => funext fun _ => Nat.add_right_comm _ _ _

/-- **More grains never spoil a legal run.** It stays legal, and the added grains stay on top. -/
theorem legal_add {N : Nat} {y : Pile} (hy : AllOnGrid N y) :
    ∀ {t : List (Nat × Nat)} {x : Pile}, Legal N t x →
      Legal N t (x + y) ∧ runTopples N t (x + y) = runTopples N t x + y
  | [], _, _ => ⟨True.intro, rfl⟩
  | (r, c) :: t, x, h => by
    have h4 : 4 ≤ (x + y) r c := Nat.le_trans h.2.1 (Nat.le_add_right _ _)
    have e : topple N r c (x + y) = topple N r c x + y := by
      funext i j
      show topple N r c (x + y) i j = topple N r c x i j + y i j
      by_cases hij : OnGrid N i j
      · have h1 := topple_ledger h4 hij
        have h2 := topple_ledger h.2.1 hij
        have h3 : (x + y) i j = x i j + y i j := rfl
        omega
      · rw [topple_off_grid hij, topple_off_grid hij, hy i j hij]
    have ih := legal_add hy h.2.2
    simp only [Legal, runTopples]
    rw [e]
    exact ⟨⟨h.1, h4, ih.1⟩, ih.2⟩

theorem legal_append {N : Nat} : ∀ {s t : List (Nat × Nat)} {z : Pile},
    Legal N s z → Legal N t (runTopples N s z) → Legal N (s ++ t) z
  | [], _, _, _, ht => ht
  | (_, _) :: _, _, _, hs, ht => ⟨hs.1, hs.2.1, legal_append hs.2.2 ht⟩

theorem run_append (N : Nat) : ∀ (s t : List (Nat × Nat)) (z : Pile),
    runTopples N (s ++ t) z = runTopples N t (runTopples N s z)
  | [], _, _ => rfl
  | (r, c) :: s, t, z => run_append N s t (topple N r c z)

/-- **Grains may be added before or after settling.** -/
theorem stabilize_add (N : Nat) (x y : Pile) (hy : AllOnGrid N y) :
    stabilize N (stabilize N x + y) = stabilize N (x + y) := by
  obtain ⟨h1, h2⟩ := legal_add hy (stabilize_sound N x).1
  obtain ⟨h3, h4⟩ := stabilize_sound N (stabilize N x + y)
  have e : runTopples N (settlingRun N x) (x + y) = stabilize N x + y := h2
  have h5 := settles_to_stabilize N (x + y) (settlingRun N x ++ settlingRun N (stabilize N x + y))
    (legal_append h1 (by rw [e]; exact h3)) (by rw [run_append, e]; exact h4)
  rw [run_append, e] at h5
  exact h5

/-- **Grains may arrive in any order.** Adding `a`, settling, adding `b` and settling ends in the
same pile as adding `b` first and `a` second. -/
theorem drops_comm {N : Nat} {a b : Pile} (z : Pile) (ha : AllOnGrid N a) (hb : AllOnGrid N b) :
    stabilize N (stabilize N (z + a) + b) = stabilize N (stabilize N (z + b) + a) := by
  rw [stabilize_add N _ b hb, stabilize_add N _ a ha, Pile.add_right_comm]

end CosmicCovenant.Sandpile
