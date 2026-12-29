import CosmicCovenant.Applications.Sandpile

/-!
# The burning test (Part X, continued)

Drop a grain on some cell of the grid, let the pile settle, and do it again. If the cell is chosen
at random each time, each cell having some chance, this is the sandpile Markov chain; its states
are the stable piles. A stable pile is recurrent if the chain can return to it from wherever it can
go. For a chain with finitely many states, such as this one, that is the usual meaning of the word.

Dhar's burning test finds the recurrent piles without following the chain. Add one grain for each
side of a cell that lies on the edge of the grid, and let the pile settle. The pile passes if it
comes back unchanged. For piles with all their grains on the grid:

* **The burning theorem.** The piles that pass are the recurrent piles (`burning_iff_recurrent`),
  and they are the piles that the chain can reach from every stable pile
  (`burning_iff_reached_from_all`).
* **Once each.** A pile passes exactly when, after the edge grains are added, every cell topples
  exactly once while the pile settles, in whatever order the cells topple (`passes_iff_once`).
* **Which piles pass.** The full pile passes, three grains on every cell (`full_passes`), and so
  does every stable pile that lies above one that passes (`passes_of_le`).
* **A program decides it.** `burnTest N z` is true exactly for the recurrent piles
  (`burnTest_iff`).

**The proof in short.** The full pile passes: every cell in the first row has an edge grain and
topples, and each row then sets off the next. Adding grains to a passing pile and settling gives a
passing pile, because grains may arrive in any order. So whatever the chain reaches from the full
pile passes. And the chain can reach a passing pile `z` from any pile of `G` grains. Take topples
back from `z`, `G` times the weight of each cell: every cell then has at least `4 G` more grains,
so this is the given pile with grains added, and it settles at `z` again.

**Credits.** The mathematics is known. The test is Dhar's (Phys. Rev. Lett. 64, 1613, 1990), who
showed that recurrent piles pass it; that the piles which pass are recurrent was shown by Majumdar
and Dhar (Physica A 185, 129, 1992). We take this division from Speer (J. Stat. Phys. 71, 61, 1993,
Section 1) and have not read the two papers themselves. Holroyd, Levine, Mészáros, Peres, Propp and
Wilson (2008, arXiv:0801.3306) prove both directions, and that each vertex fires exactly once, for
Eulerian directed graphs with a sink (Lemma 4.1); their Lemma 2.17 gives equivalent definitions of
recurrent for directed graphs with a global sink.

Bou-Rabee's `laplacian-growth-lean` (github.com/nitromannitol/laplacian-growth-lean, Lean 4 with
Mathlib) has machine-checked proofs of the burning test, with every vertex toppling exactly once,
for finite Eulerian directed graphs with a sink; the square grid is a case of this. Mavani and
Pflueger (2026, arXiv:2606.16679, Lean 4 with Mathlib) formalized a form of Dhar's algorithm for
superstable configurations. The proofs here are for the square grid; they use no library beyond
core Lean, and not the axiom of choice.

Only square grids are treated. How many recurrent piles there are is not proved here;
`sandpile/tests.py` counts them on the grids up to 3 × 3 and finds the determinant of the grid
Laplacian each time.
-/

namespace CosmicCovenant.Sandpile

/-! ## Recurrent piles and the test -/

/-- `Chain N a b`: dropping grains on the grid one at a time, and settling after each, can lead
from `a` to `b`. -/
inductive Chain (N : Nat) : Pile → Pile → Prop where
  | refl (a : Pile) : Chain N a a
  | drop {a b : Pile} {r c : Nat} (hrc : OnGrid N r c)
      (rest : Chain N (stabilize N (a + grain r c)) b) : Chain N a b

/-- A stable pile to which the chain can return from wherever it can go. -/
def IsRecurrent (N : Nat) (z : Pile) : Prop := IsStable N z ∧ ∀ b, Chain N z b → Chain N b z

/-- Dhar's burning test: add the edge grains, settle, and be back at `z`. -/
def PassesBurningTest (N : Nat) (z : Pile) : Prop := stabilize N (z + edgeGrains N) = z

/-- The burning test as a program: settle once, then compare cell by cell. -/
def burnTest (N : Nat) (z : Pile) : Bool :=
  let y := stabilize N (z + edgeGrains N)
  (allSites N).all fun v => decide (y v.1 v.2 = z v.1 v.2)

/-! ### Small facts -/

theorem edgeGrains_onGrid (N : Nat) : AllOnGrid N (edgeGrains N) := fun _ _ h => ifN h

theorem flat_onGrid (N k : Nat) : AllOnGrid N (flat N k) := fun _ _ h => ifN h

theorem grain_onGrid {N r c : Nat} (h : OnGrid N r c) : AllOnGrid N (grain r c) :=
  fun i j hij => ifN (fun e => hij (by rw [e.1, e.2]; exact h))

theorem add_onGrid {N : Nat} {x y : Pile} (hx : AllOnGrid N x) (hy : AllOnGrid N y) :
    AllOnGrid N (x + y) := fun r c h => by
  show x r c + y r c = 0
  rw [hx r c h, hy r c h]

theorem stabilize_onGrid {N : Nat} {z : Pile} (hz : AllOnGrid N z) : AllOnGrid N (stabilize N z) :=
  fun r c h => run_off_grid h _ (hz r c h)

theorem stabilize_of_stable {N : Nat} {z : Pile} (hz : IsStable N z) : stabilize N z = z :=
  (settles_to_stabilize N z [] True.intro hz).symm

theorem passes_stable {N : Nat} {z : Pile} (h : PassesBurningTest N z) : IsStable N z := by
  have h1 := (stabilize_sound N (z + edgeGrains N)).2
  have h2 : stabilize N (z + edgeGrains N) = z := h
  rw [h2] at h1
  exact h1

/-! ## Every cell topples exactly once -/

/- Row by row from the top: a cell in the first row has an edge grain, and any other cell has a
neighbour above it that toppled. -/
theorem all_topple {N : Nat} {u : Pile}
    (h : ∀ i j, OnGrid N i j → edgeGrains N i j + nbrSum u i j ≤ 4 * u i j) :
    ∀ i j, OnGrid N i j → 1 ≤ u i j := by
  intro i
  induction i with
  | zero => exact fun j hij => absurd hij.1.1 (Nat.not_succ_le_zero 0)
  | succ i ih =>
    intro j hij
    have h1 := h (i + 1) j hij
    have h2 : nbrSum u (i + 1) j =
        u i j + u (i + 1 + 1) j + u (i + 1) (j - 1) + u (i + 1) (j + 1) := rfl
    by_cases hi : OnGrid N i j
    · have := ih j hi
      omega
    · have h3 : i + 1 = 1 := by
        rcases Nat.eq_zero_or_pos i with e | e
        · rw [e]
        · exact absurd ⟨⟨e, Nat.le_of_succ_le hij.1.2⟩, hij.2⟩ hi
      have h4 : edgeGrains N (i + 1) j = _ := ifP hij
      rw [ifP h3] at h4
      omega

theorem topples_once {N : Nat} {z : Pile} (hz : IsStable N z) {s : List (Nat × Nat)}
    (hs : Legal N s (z + edgeGrains N)) (i j : Nat) : countSite s i j ≤ flat N 1 i j :=
  least_action hs (fun i j hij => by
    have e : flat N 1 i j = 1 := ifP hij
    have := hz i j hij
    have := four_sides hij
    show z i j + edgeGrains N i j + nbrSum (flat N 1) i j < 4 * flat N 1 i j + 4
    omega) i j

/-- **Once each.** Take any legal run that settles the pile with its edge grains added. The pile
passes the burning test exactly when every cell topples exactly once in that run. -/
theorem passes_iff_once {N : Nat} {z : Pile} (hz : AllOnGrid N z) {s : List (Nat × Nat)}
    (hs : Legal N s (z + edgeGrains N)) (hst : IsStable N (runTopples N s (z + edgeGrains N))) :
    PassesBurningTest N z ↔ ∀ i j, OnGrid N i j → countSite s i j = 1 := by
  have hend := settles_to_stabilize N _ s hs hst
  constructor
  · intro h i j hij
    have hb : stabilize N (z + edgeGrains N) = z := h
    rw [hb] at hend
    have h1 : countSite s i j ≤ flat N 1 i j := topples_once (passes_stable h) hs i j
    have h2 := all_topple (N := N) (u := countSite s) (fun i j hij => by
      have h3 := run_ledger hij hs
      rw [hend] at h3
      have e : (z + edgeGrains N) i j = z i j + edgeGrains N i j := rfl
      omega) i j hij
    have e : flat N 1 i j = 1 := ifP hij
    omega
  · intro h
    show stabilize N (z + edgeGrains N) = z
    rw [← hend]
    funext i j
    by_cases hij : OnGrid N i j
    · have e : countSite s = flat N 1 := funext fun a => funext fun b => by
        by_cases hab : OnGrid N a b
        · rw [h a b hab]; exact (ifP hab).symm
        · rw [count_off_grid hab hs]; exact (ifN hab).symm
      have h1 := run_ledger hij hs
      have h2 := four_sides hij
      have e1 : (z + edgeGrains N) i j = z i j + edgeGrains N i j := rfl
      rw [h i j hij, e] at h1
      omega
    · rw [run_off_grid hij s (add_onGrid hz (edgeGrains_onGrid N) i j hij), hz i j hij]

/-- **The full pile passes**: three grains on every cell. -/
theorem full_passes (N : Nat) : PassesBurningTest N (flat N 3) := by
  have h3 : ∀ {i j}, OnGrid N i j → flat N 3 i j = 3 := fun hij => ifP hij
  obtain ⟨hs, hst⟩ := stabilize_sound N (flat N 3 + edgeGrains N)
  refine (passes_iff_once (flat_onGrid N 3) hs hst).2 (fun i j hij => ?_)
  have h1 := topples_once (fun i j hij => by rw [h3 hij]; exact Nat.le_refl 4) hs i j
  have h2 := all_topple (N := N) (u := countSite (settlingRun N (flat N 3 + edgeGrains N)))
    (fun i j hij => by
      have h4 := run_ledger hij hs
      have h5 := hst i j hij
      have e : (flat N 3 + edgeGrains N) i j = flat N 3 i j + edgeGrains N i j := rfl
      have e1 := h3 hij
      show edgeGrains N i j + nbrSum _ i j ≤ 4 * countSite _ i j
      have h6 : runTopples N (settlingRun N (flat N 3 + edgeGrains N)) (flat N 3 + edgeGrains N) i j
        < 4 := h5
      omega) i j hij
  have e : flat N 1 i j = 1 := ifP hij
  omega

/-- **Adding grains and settling keeps a pile passing.** -/
theorem passes_add {N : Nat} {z w : Pile} (h : PassesBurningTest N z) (hw : AllOnGrid N w) :
    PassesBurningTest N (stabilize N (z + w)) := by
  have h1 : stabilize N (z + edgeGrains N) = z := h
  show stabilize N (stabilize N (z + w) + edgeGrains N) = stabilize N (z + w)
  rw [stabilize_add N _ _ (edgeGrains_onGrid N), Pile.add_right_comm, ← stabilize_add N _ w hw, h1]

/-- **A stable pile above a passing pile passes.** -/
theorem passes_of_le {N : Nat} {z y : Pile} (h : PassesBurningTest N z) (hle : ∀ r c, z r c ≤ y r c)
    (hy : AllOnGrid N y) (hst : IsStable N y) : PassesBurningTest N y := by
  have h1 := passes_add h (w := fun r c => y r c - z r c) (fun r c hrc => by
    show y r c - z r c = 0
    rw [hy r c hrc, Nat.zero_sub])
  have e : z + (fun r c => y r c - z r c) = y :=
    funext fun r => funext fun c => Nat.add_sub_cancel' (hle r c)
  rw [e, stabilize_of_stable hst] at h1
  exact h1

/-! ## One grain at a time, or all at once -/

theorem reaches_of_chain {N : Nat} {a b : Pile} (h : Chain N a b) :
    IsStable N a → ∃ w, AllOnGrid N w ∧ stabilize N (a + w) = b := by
  induction h with
  | refl a => exact fun ha => ⟨fun _ _ => 0, fun _ _ _ => rfl, stabilize_of_stable ha⟩
  | drop hrc _ ih =>
    intro _
    obtain ⟨w, hw, e⟩ := ih (stabilize_sound N _).2
    refine ⟨grain _ _ + w, add_onGrid (grain_onGrid hrc) hw, ?_⟩
    rw [← Pile.add_assoc, ← stabilize_add N _ w hw]; exact e

theorem sumRange_pos {f : Nat → Nat} : ∀ {n : Nat}, 0 < sumRange n f →
    ∃ k, (1 ≤ k ∧ k ≤ n) ∧ 0 < f k
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, h => by
    rcases Nat.eq_zero_or_pos (f (n + 1)) with h0 | h0
    · obtain ⟨k, h1, h2⟩ := sumRange_pos (n := n) (f := f) (by simp only [sumRange] at h; omega)
      exact ⟨k, ⟨h1.1, Nat.le_succ_of_le h1.2⟩, h2⟩
    · exact ⟨n + 1, ⟨Nat.succ_le_succ (Nat.zero_le n), Nat.le_refl _⟩, h0⟩

theorem chain_of_add {N : Nat} : ∀ (n : Nat) (a w : Pile), AllOnGrid N w → totalGrains N w = n →
    Chain N (stabilize N a) (stabilize N (a + w))
  | 0, a, w, hw, hn => by
    have e : a + w = a := funext fun i => funext fun j => by
      show a i j + w i j = a i j
      by_cases hij : OnGrid N i j
      · have h1 : w i j ≤ totalGrains N w := le_gridSum w hij
        omega
      · rw [hw i j hij, Nat.add_zero]
    rw [e]; exact Chain.refl _
  | n + 1, a, w, hw, hn => by
    -- `w` is a grain on some cell `(r, c)`, and the rest
    obtain ⟨r, hr, h1⟩ := sumRange_pos (n := N) (f := fun r => sumRange N fun c => w r c)
      (by have h1 : sumRange N (fun r => sumRange N fun c => w r c) = n + 1 := hn; omega)
    obtain ⟨c, hc, h2⟩ := sumRange_pos h1
    have e : w = grain r c + fun i j => w i j - grain r c i j := by
      funext i j
      show w i j = (if i = r ∧ j = c then 1 else 0) + (w i j - if i = r ∧ j = c then 1 else 0)
      by_cases h : i = r ∧ j = c
      · rw [ifP h, h.1, h.2]; omega
      · rw [ifN h]; omega
    have h3 : totalGrains N (fun i j => w i j - grain r c i j) = n := by
      have h4 : totalGrains N w = totalGrains N (grain r c) +
          totalGrains N (fun i j => w i j - grain r c i j) :=
        (congrArg (totalGrains N) e).trans (gridSum_add N _ _)
      have h5 : totalGrains N (grain r c) = 1 := (gridSum_single N r c 1).trans (ifP ⟨hr, hc⟩)
      omega
    have ih := chain_of_add n (a + grain r c) (fun i j => w i j - grain r c i j)
      (fun i j hij => by show w i j - _ = 0; rw [hw i j hij, Nat.zero_sub]) h3
    rw [Pile.add_assoc, ← e, ← stabilize_add N a _ (grain_onGrid ⟨hr, hc⟩)] at ih
    exact Chain.drop ⟨hr, hc⟩ ih

/-- **One grain at a time, or all at once.** From a stable pile the chain leads exactly to the
piles that come from adding some grains all at once and settling once. -/
theorem chain_iff {N : Nat} {a b : Pile} (ha : IsStable N a) :
    Chain N a b ↔ ∃ w, AllOnGrid N w ∧ stabilize N (a + w) = b := by
  constructor
  · exact fun h => reaches_of_chain h ha
  · rintro ⟨w, hw, rfl⟩
    have h := chain_of_add _ a w hw rfl
    rw [stabilize_of_stable ha] at h
    exact h

/-! ## What settles at a passing pile -/

theorem count_append (i j : Nat) : ∀ s t : List (Nat × Nat),
    countSite (s ++ t) i j = countSite s i j + countSite t i j
  | [], _ => (Nat.zero_add _).symm
  | (r, c) :: s, t => by
    show (if i = r ∧ j = c then 1 else 0) + countSite (s ++ t) i j = _
    rw [count_append i j s t, ← Nat.add_assoc]; rfl

theorem burn_again {N : Nat} {z : Pile} (hz : AllOnGrid N z) (h : PassesBurningTest N z) :
    ∀ k : Nat, ∃ t, Legal N t (z + fun i j => k * edgeGrains N i j) ∧
      ∀ i j, OnGrid N i j → countSite t i j = k
  | 0 => ⟨[], True.intro, fun _ _ _ => rfl⟩
  | k + 1 => by
    obtain ⟨t, h1, h2⟩ := burn_again hz h k
    obtain ⟨h3, h4⟩ := stabilize_sound N (z + edgeGrains N)
    have h5 : runTopples N (settlingRun N (z + edgeGrains N)) (z + edgeGrains N) = z := h
    obtain ⟨h6, h7⟩ := legal_add (y := fun i j => k * edgeGrains N i j)
      (fun i j hij => congrArg (k * ·) (edgeGrains_onGrid N i j hij)) h3
    rw [h5] at h7
    have e : (z + fun i j => (k + 1) * edgeGrains N i j) =
        z + edgeGrains N + fun i j => k * edgeGrains N i j := by
      funext i j
      show z i j + (k + 1) * edgeGrains N i j = z i j + edgeGrains N i j + k * edgeGrains N i j
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨settlingRun N (z + edgeGrains N) ++ t, ?_, fun i j hij => ?_⟩
    · rw [e]; exact legal_append h6 (by rw [h7]; exact h1)
    · rw [count_append, (passes_iff_once hz h3 h4).1 h i j hij, h2 i j hij, Nat.add_comm]

/-- **What settles at a passing pile.** If toppling each cell `u` times would turn `b` into a
passing pile `z`, whether or not such topples are legal, then `b` settles at `z`. -/
theorem settles_at_passing {N : Nat} {z b : Pile} {u : Nat → Nat → Nat} (hz : AllOnGrid N z)
    (h : PassesBurningTest N z) (hb : AllOnGrid N b) (hu : AllOnGrid N u)
    (e : ∀ i j, OnGrid N i j → b i j + nbrSum u i j = z i j + 4 * u i j) :
    stabilize N b = z := by
  obtain ⟨hs, hst⟩ := stabilize_sound N b
  have h1 : ∀ i j, countSite (settlingRun N b) i j ≤ u i j := least_action hs (fun i j hij => by
    have := e i j hij
    have := passes_stable h i j hij
    omega)
  -- burn `z` often enough, `K` times: with `v + u = K` on every cell, `v` topples lead to `b`
  let K := gridSum N u
  have hK : ∀ i j, u i j ≤ K * flat N 1 i j := fun i j => by
    by_cases hij : OnGrid N i j
    · have e1 : flat N 1 i j = 1 := ifP hij
      rw [e1, Nat.mul_one]; exact le_gridSum u hij
    · rw [hu i j hij]; exact Nat.zero_le _
  let v : Pile := fun i j => K * flat N 1 i j - u i j
  have hv : v + u = fun i j => K * flat N 1 i j :=
    funext fun i => funext fun j => Nat.sub_add_cancel (hK i j)
  obtain ⟨t, h2, h3⟩ := burn_again hz h K
  -- so `v` topples and then those that settle `b` would settle the burning pile
  have h4 : ∀ i j, countSite t i j ≤ (v + countSite (settlingRun N b)) i j :=
    least_action h2 (fun i j hij => by
      have e1 := e i j hij
      have e2 := run_ledger hij hs
      have e3 : runTopples N (settlingRun N b) b i j < 4 := hst i j hij
      have e4 : nbrSum v i j + nbrSum u i j = K * nbrSum (flat N 1) i j := by
        rw [← nbrSum_add, hv, nbrSum_mul]
      have e5 : v i j + u i j = K * flat N 1 i j := congrFun (congrFun hv i) j
      have e6 : K * nbrSum (flat N 1) i j + K * edgeGrains N i j = K * 4 := by
        rw [← Nat.mul_add, four_sides hij]
      have e7 : flat N 1 i j = 1 := ifP hij
      rw [e7] at e5
      show z i j + K * edgeGrains N i j + nbrSum (v + countSite (settlingRun N b)) i j <
        4 * (v i j + countSite (settlingRun N b) i j) + 4
      rw [nbrSum_add]
      omega)
  have h5 : countSite (settlingRun N b) = u := funext fun i => funext fun j => by
    by_cases hij : OnGrid N i j
    · have e1 : countSite t i j ≤ v i j + countSite (settlingRun N b) i j := h4 i j
      have e2 : v i j + u i j = K * flat N 1 i j := congrFun (congrFun hv i) j
      have e3 : flat N 1 i j = 1 := ifP hij
      have e4 := h1 i j
      rw [h3 i j hij] at e1
      rw [e3] at e2
      omega
    · rw [count_off_grid hij hs, hu i j hij]
  funext i j
  by_cases hij : OnGrid N i j
  · have e1 := run_ledger hij hs
    have e2 := e i j hij
    rw [h5] at e1
    show runTopples N (settlingRun N b) b i j = z i j
    omega
  · rw [stabilize_onGrid hb i j hij, hz i j hij]

/-! ## The burning theorem -/

/- Take `G * weight` topples back from `z`, where `G` is the number of grains of `a`. By `weight_eq`
this puts at least `4 G` more grains on every cell, so the new pile `b` lies above `a`. -/
theorem reached_of_passes {N : Nat} {z a : Pile} (hz : AllOnGrid N z) (h : PassesBurningTest N z)
    (ha : AllOnGrid N a) : ∃ w, AllOnGrid N w ∧ stabilize N (a + w) = z := by
  let G := totalGrains N a
  let b : Pile := fun i j => if OnGrid N i j then z i j + G * (4 + edgeDrop N i j) else 0
  have hb : AllOnGrid N b := fun i j hij => ifN hij
  have eb : ∀ {i j}, OnGrid N i j → b i j = z i j + G * (4 + edgeDrop N i j) := fun hij => ifP hij
  have hab : ∀ i j, a i j ≤ b i j := fun i j => by
    by_cases hij : OnGrid N i j
    · have h1 : a i j ≤ G := le_gridSum a hij
      have h2 : G * 1 ≤ G * (4 + edgeDrop N i j) := Nat.mul_le_mul_left G (by omega)
      rw [eb hij]; omega
    · rw [ha i j hij]; exact Nat.zero_le _
  have hsettle : stabilize N b = z :=
    settles_at_passing (u := fun i j => G * weight N i j) hz h hb
      (fun i j hij => congrArg (G * ·) (ifN hij))
      (fun i j hij => by
        have e : 4 * (G * weight N i j) =
            G * nbrSum (weight N) i j + G * (4 + edgeDrop N i j) := by
          rw [Nat.mul_left_comm, weight_eq hij, Nat.mul_add]
        show b i j + nbrSum (fun i j => G * weight N i j) i j = z i j + 4 * (G * weight N i j)
        rw [eb hij, nbrSum_mul]
        omega)
  refine ⟨fun i j => b i j - a i j, fun i j hij => ?_, ?_⟩
  · show b i j - a i j = 0
    rw [hb i j hij, Nat.zero_sub]
  · have e : (a + fun i j => b i j - a i j) = b :=
      funext fun i => funext fun j => Nat.add_sub_cancel' (hab i j)
    rw [e]; exact hsettle

/-- **The burning theorem, by reaching.** A pile passes the burning test exactly when the chain can
reach it from every stable pile on the grid. -/
theorem burning_iff_reached_from_all {N : Nat} {z : Pile} (hz : AllOnGrid N z) :
    PassesBurningTest N z ↔ ∀ a, AllOnGrid N a → IsStable N a → Chain N a z := by
  constructor
  · exact fun h a ha hst => (chain_iff hst).2 (reached_of_passes hz h ha)
  · intro h
    have hf := passes_stable (full_passes N)
    obtain ⟨w, hw, e⟩ := (chain_iff hf).1 (h _ (flat_onGrid N 3) hf)
    rw [← e]; exact passes_add (full_passes N) hw

/-- **The burning theorem** (Dhar; Majumdar and Dhar). A pile passes the burning test exactly when
it is recurrent. -/
theorem burning_iff_recurrent {N : Nat} {z : Pile} (hz : AllOnGrid N z) :
    PassesBurningTest N z ↔ IsRecurrent N z := by
  constructor
  · intro h
    refine ⟨passes_stable h, fun b hb => ?_⟩
    obtain ⟨w, hw, rfl⟩ := (chain_iff (passes_stable h)).1 hb
    exact (burning_iff_reached_from_all hz).1 h _ (stabilize_onGrid (add_onGrid hz hw))
      (stabilize_sound N _).2
  · rintro ⟨hst, h⟩
    -- the chain can go from `z` to the full pile, so it can come back
    have h1 := (burning_iff_reached_from_all (flat_onGrid N 3)).1 (full_passes N) z hz hst
    obtain ⟨w, hw, e⟩ := (chain_iff (passes_stable (full_passes N))).1 (h _ h1)
    rw [← e]; exact passes_add (full_passes N) hw

/-! ## The program -/

/-- **The program decides which piles are recurrent.** -/
theorem burnTest_iff {N : Nat} {z : Pile} (hz : AllOnGrid N z) :
    burnTest N z = true ↔ IsRecurrent N z := by
  have e : burnTest N z =
    (allSites N).all fun v => decide (stabilize N (z + edgeGrains N) v.1 v.2 = z v.1 v.2) := rfl
  rw [e]
  constructor
  · intro h
    refine (burning_iff_recurrent hz).1 (funext fun i => funext fun j => ?_)
    by_cases hij : OnGrid N i j
    · exact of_decide_eq_true (List.all_eq_true.mp h (i, j) (mem_allSites hij))
    · rw [stabilize_onGrid (add_onGrid hz (edgeGrains_onGrid N)) i j hij, hz i j hij]
  · intro h
    have h1 : stabilize N (z + edgeGrains N) = z := (burning_iff_recurrent hz).2 h
    rw [h1]
    exact List.all_eq_true.mpr (fun _ _ => decide_eq_true rfl)

end CosmicCovenant.Sandpile
