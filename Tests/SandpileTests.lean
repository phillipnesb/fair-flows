import CosmicCovenant.Applications.SandpileRecurrence
import CosmicCovenant.Applications.SandpileGraph

/-!
# Tests for the sandpile (Part X)

Closed facts on small grids, checked by the kernel with `decide`; only the count of 192 piles is
computed by running the program with `#eval`. The first half shows that the definitions do what
their comments say. The second half gives, for hypotheses that may look
superfluous, a case that fails without them.
-/

namespace CosmicCovenant.SandpileTests

open CosmicCovenant.Sandpile

/-- The pile on the `N × N` grid with the given rows. -/
def pile (N : Nat) (rows : List (List Nat)) : Pile := fun r c =>
  if OnGrid N r c then (rows.getD (r - 1) []).getD (c - 1) 0 else 0

/-- The rows of a pile. -/
def rows (N : Nat) (z : Pile) : List (List Nat) :=
  (List.range N).map fun r => (List.range N).map fun c => z (r + 1) (c + 1)

theorem pile_onGrid (N : Nat) (l : List (List Nat)) : AllOnGrid N (pile N l) := fun _ _ h => ifN h

/-! ## The definitions at work -/

-- A topple in the middle, on the edge and in the corner of a 3 × 3 grid.
example : rows 3 (topple 3 2 2 (pile 3 [[0, 0, 0], [0, 4, 0], [0, 0, 0]])) =
    [[0, 1, 0], [1, 0, 1], [0, 1, 0]] := by decide
example : rows 3 (topple 3 1 2 (pile 3 [[0, 4, 0], [0, 0, 0], [0, 0, 0]])) =
    [[1, 0, 1], [0, 1, 0], [0, 0, 0]] := by decide
example : rows 3 (topple 3 1 1 (pile 3 [[4, 0, 0], [0, 0, 0], [0, 0, 0]])) =
    [[0, 1, 0], [1, 0, 0], [0, 0, 0]] := by decide

-- The edge grains: as many as a topple of that cell sends over the edge.
example : rows 3 (edgeGrains 3) = [[2, 1, 2], [1, 0, 1], [2, 1, 2]] := by decide
example : rows 1 (edgeGrains 1) = [[4]] := by decide

-- Sixteen grains on the middle cell settle after nine topples, five of them in the middle.
example : rows 3 (stabilize 3 (pile 3 [[0, 0, 0], [0, 16, 0], [0, 0, 0]])) =
    [[2, 1, 2], [1, 0, 1], [2, 1, 2]] := by decide
example : (settlingRun 3 (pile 3 [[0, 0, 0], [0, 16, 0], [0, 0, 0]])).length = 9 ∧
    countSite (settlingRun 3 (pile 3 [[0, 0, 0], [0, 16, 0], [0, 0, 0]])) 2 2 = 5 := by decide

-- The two bounds on that run: nine topples, against 32 and 32.
example : potential 3 (pile 3 [[0, 0, 0], [0, 16, 0], [0, 0, 0]]) / 4 = 32 ∧
    totalGrains 3 (pile 3 [[0, 0, 0], [0, 16, 0], [0, 0, 0]]) * (3 + 1) ^ 2 / 8 = 32 := by decide

-- Recurrent and not recurrent, on the 2 × 2 grid. It is not the number of grains that decides:
-- the first pile has four grains, the second has six.
example : IsRecurrent 2 (pile 2 [[2, 1], [1, 0]]) :=
  (burnTest_iff (pile_onGrid 2 _)).1 (by decide)
example : ¬ IsRecurrent 2 (pile 2 [[3, 3], [0, 0]]) := fun h =>
  absurd ((burnTest_iff (pile_onGrid 2 _)).2 h) (by decide)

-- The full pile is recurrent on every grid. The empty pile is not, on the 2 × 2 grid.
example (N : Nat) : IsRecurrent N (flat N 3) :=
  (burning_iff_recurrent (flat_onGrid N 3)).1 (full_passes N)
example : ¬ IsRecurrent 2 (flat 2 0) := fun h =>
  absurd ((burnTest_iff (flat_onGrid 2 0)).2 h) (by decide)

-- 192 of the 256 stable piles on the 2 × 2 grid pass the burning test.
/-- info: 192 -/
#guard_msgs in
#eval ((List.range 256).filter fun k =>
  burnTest 2 (pile 2 [[k % 4, k / 4 % 4], [k / 16 % 4, k / 64]])).length

/-! ## Why the hypotheses are there -/

-- `run_eq_of_count` needs legal runs. With three grains on (1, 1) and four on (1, 2), toppling
-- (1, 2) first is legal and toppling (1, 1) first is not, and the two orders end differently.
example : rows 2 (runTopples 2 [(1, 2), (1, 1)] (pile 2 [[3, 4], [0, 0]])) = [[0, 1], [1, 1]] := by
  decide
example : rows 2 (runTopples 2 [(1, 1), (1, 2)] (pile 2 [[3, 4], [0, 0]])) = [[1, 1], [1, 1]] := by
  decide

-- `least_action_forced` counts in integers: a cell with three grains that topples owes one.
example : forceRun 2 [(1, 2)] (fun r c => (pile 2 [[4, 3], [0, 0]] r c : Int)) 1 2 = -1 := by decide

-- `cell_le_start` compares a cell with the whole pile. A limit on every single cell would not
-- last: here each cell starts below `2 ^ 62 - 1`, and one legal topple brings a cell to it.
def nearLimit : Pile := pile 2 [[2 ^ 62 - 2, 4], [0, 0]]
example : (rows 2 nearLimit).all (fun row => row.all fun x => decide (x < 2 ^ 62 - 1)) = true := by
  decide
example : 4 ≤ nearLimit 1 2 ∧ topple 2 1 2 nearLimit 1 1 = 2 ^ 62 - 1 := by decide

-- `passes_of_le` needs a stable pile. On one cell three grains pass the test and four do not.
example : burnTest 1 (pile 1 [[3]]) = true ∧ burnTest 1 (pile 1 [[4]]) = false := by decide

-- `stabilize_add` needs the added grains on the grid. A grain off the grid, at (5, 5), stays if
-- it is added after the last topple and is gone if it is added before.
example : stabilize 1 (stabilize 1 (pile 1 [[4]]) + grain 5 5) 5 5 = 1 ∧
    stabilize 1 (pile 1 [[4]] + grain 5 5) 5 5 = 0 := by decide

/-! ## Graphs

The grid is a graph in the sense of `SandpileGraph.lean`. So is a ring of three sites, where each
site needs two chips to fire; one goes to the next site and one is gone. -/

def gridGraph (N : Nat) : Graph.ChipFiring (Nat × Nat) where
  need := fun _ => 4
  give := fun v x => if OnGrid N x.1 x.2 ∧ Next v.1 v.2 x.1 x.2 then 1 else 0

-- The sixteen grains from above, once more, as chips on that graph.
example : (allSites 3).map (Graph.run (gridGraph 3)
      (settlingRun 3 (pile 3 [[0, 0, 0], [0, 16, 0], [0, 0, 0]]))
      (fun v => if v = (2, 2) then 16 else 0)) = [2, 1, 2, 1, 0, 1, 2, 1, 2] := by decide

def ring : Graph.ChipFiring (Fin 3) where
  need := fun _ => 2
  give := fun v x => if x = v + 1 then 1 else 0

/-- Three chips on site 0 and three on site 1. -/
def chips : Fin 3 → Int := fun v => if v = 2 then 0 else 3

-- Two legal runs that start at different sites settle these chips the same way: sites 0, 1 and 2
-- fire twice, twice and once, and one chip is left, on site 1.
example : Graph.Legal ring [0, 1, 1, 2, 0] chips :=
  ⟨by decide, by decide, by decide, by decide, by decide, True.intro⟩
example : Graph.Legal ring [1, 0, 1, 2, 0] chips :=
  ⟨by decide, by decide, by decide, by decide, by decide, True.intro⟩
example : [0, 1, 2].map (Graph.run ring [0, 1, 1, 2, 0] chips) = [0, 1, 0] ∧
    [0, 1, 2].map (Graph.run ring [1, 0, 1, 2, 0] chips) = [0, 1, 0] := by decide

end CosmicCovenant.SandpileTests
