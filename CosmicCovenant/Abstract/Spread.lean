import CosmicCovenant.Abstract.Sweep

/-!
# Spread at equilibrium along two-way links

A `Walk pairs i k n` is an `n`-step walk from `i` to `k` along links present in `pairs` in both
orientations. In a balanced state (`f u ≤ f v + 1` on every pair), the values at the ends of
such a walk differ by at most `n`; so iterated sweeps over a schedule whose two-way walks have
length at most `D` reach a state with spread at most `D`. The bound is attained: on a path with
`n` links the staircase is settled with spread exactly `n` (`diameter_law_tight`).
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Spread

variable {ι : Type u}

/-- `Walk pairs i k n`: an `n`-step walk from `i` to `k` using only links present in `pairs` in
    both orientations. -/
inductive Walk (pairs : List (ι × ι)) : ι → ι → Nat → Prop
  | refl (i : ι) : Walk pairs i i 0
  | step {i j k : ι} {n : Nat} :
      (i, j) ∈ pairs → (j, i) ∈ pairs → Walk pairs j k n → Walk pairs i k (n + 1)

/-- If every scheduled pair satisfies `f u ≤ f v + 1`, values at the two ends of an `n`-step
    walk differ by at most `n`. -/
theorem Walk.spread {pairs : List (ι × ι)} {f : ι → Nat}
    (hb : ∀ e ∈ pairs, f e.1 ≤ f e.2 + 1) {i k : ι} {n : Nat} (w : Walk pairs i k n) :
    f i ≤ f k + n ∧ f k ≤ f i + n := by
  induction w with
  | refl _ => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | @step i j k n hij hji _ ih =>
      have h1 : f i ≤ f j + 1 := hb _ hij
      have h2 : f j ≤ f i + 1 := hb _ hji
      exact ⟨by omega, by omega⟩

/-- If any two listed indices are joined by a walk of length at most `D`, a balanced state has
    spread at most `D`. -/
theorem spread_le_of_walks {pairs : List (ι × ι)} {f : ι → Nat}
    (hb : ∀ e ∈ pairs, f e.1 ≤ f e.2 + 1) (L : List ι) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) :
    ∀ i ∈ L, ∀ k ∈ L, f i ≤ f k + D := by
  intro i hi k hk
  obtain ⟨n, hn, w⟩ := hconn i hi k hk
  have := (w.spread hb).1
  omega

variable [DecidableEq ι]

/-- If any two listed indices are joined by a two-way walk of length `≤ D`, iterated sweeps
    reach, within `Σ (f i)² / 2` repetitions, a state whose values on `L` differ by at most
    `D`. -/
theorem sweep_reaches_spread_le {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) (hf : ∀ i, c ≤ f i) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) :
    ∃ k, k ≤ sqSumOver L f / 2 ∧
      ∀ i ∈ L, ∀ j ∈ L, iter (sweep c pairs) k f i ≤ iter (sweep c pairs) k f j + D := by
  obtain ⟨k, hk, hbal⟩ := sweep_reaches_balanced hL c pairs hS f hf
  exact ⟨k, hk, spread_le_of_walks hbal L D hconn⟩

end Spread

/-! ## The bound is attained

`sweep_reaches_spread_le` says a settled state has spread at most `D` when every two nodes are
joined by a walk of at most `D` steps. This section shows that `D` cannot be lowered: on a line
of nodes the staircase is settled and its ends differ by exactly the length of the line. -/

/-- The path with `n` links on the nodes `0, …, n`, each link listed in both directions. -/
def pathPairs : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (n, n + 1) :: (n + 1, n) :: pathPairs n

theorem mem_pathPairs {n : Nat} {e : Nat × Nat} (h : e ∈ pathPairs n) :
    (e.2 = e.1 + 1 ∨ e.1 = e.2 + 1) ∧ e.1 ≤ n ∧ e.2 ≤ n := by
  induction n with
  | zero => exact nomatch h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Or.inl rfl, Nat.le_succ n, Nat.le_refl _⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨Or.inr rfl, Nat.le_refl _, Nat.le_succ n⟩
      · have := ih h
        exact ⟨this.1, Nat.le_succ_of_le this.2.1, Nat.le_succ_of_le this.2.2⟩

theorem link_mem_pathPairs {n i : Nat} (h : i < n) :
    (i, i + 1) ∈ pathPairs n ∧ (i + 1, i) ∈ pathPairs n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    rcases Nat.lt_or_ge i n with hlt | hge
    · have := ih hlt
      exact ⟨List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr this.1))),
             List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr this.2)))⟩
    · have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      subst hin
      exact ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))⟩

/-- Walking down the path: `d` steps from `k + d` to `k`. -/
theorem walk_down (n k : Nat) : ∀ d, k + d ≤ n → Walk (pathPairs n) (k + d) k d
  | 0, _ => Walk.refl k
  | d + 1, h => by
    have hl := link_mem_pathPairs (n := n) (i := k + d) (by omega)
    exact Walk.step hl.2 hl.1 (walk_down n k d (by omega))

/-- Walking up the path: `d` steps from `k` to `k + d`. -/
theorem walk_up (n : Nat) : ∀ d k, k + d ≤ n → Walk (pathPairs n) k (k + d) d
  | 0, k, _ => Walk.refl k
  | d + 1, k, h => by
    have hl := link_mem_pathPairs (n := n) (i := k) (by omega)
    have w := walk_up n d (k + 1) (by omega)
    have e : k + 1 + d = k + (d + 1) := by omega
    rw [e] at w
    exact Walk.step hl.1 hl.2 w

/-- Any two nodes of the path are joined by a walk of at most `n` steps. -/
theorem path_walks (n : Nat) {i k : Nat} (hi : i ≤ n) (hk : k ≤ n) :
    ∃ m, m ≤ n ∧ Walk (pathPairs n) i k m := by
  rcases Nat.le_total i k with h | h
  · refine ⟨k - i, by omega, ?_⟩
    have w := walk_up n (k - i) i (by omega)
    have e : i + (k - i) = k := by omega
    rw [e] at w
    exact w
  · refine ⟨i - k, by omega, ?_⟩
    have w := walk_down n k (i - k) (by omega)
    have e : k + (i - k) = i := by omega
    rw [e] at w
    exact w

/-- The staircase: node `i` holds `c + i`. -/
def stair (c : Nat) : Nat → Nat := fun i => c + i

/-- Neighbours on the staircase differ by one, so no link has anything to move. -/
theorem stair_balanced (c n : Nat) : ∀ e ∈ pathPairs n, stair c e.1 ≤ stair c e.2 + 1 := by
  intro e he
  have := (mem_pathPairs he).1
  unfold stair
  omega

/-- The nodes `n, …, 1, 0` of the path. -/
def pathNodes : Nat → List Nat
  | 0 => [0]
  | n + 1 => (n + 1) :: pathNodes n

theorem mem_pathNodes {n i : Nat} : i ∈ pathNodes n ↔ i ≤ n := by
  induction n with
  | zero =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_refl 0
      · exact nomatch h
    · intro h
      have e : i = 0 := Nat.le_antisymm h (Nat.zero_le i)
      rw [e]; exact List.mem_cons.mpr (Or.inl rfl)
  | succ n ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (ih.mp h)
    · intro h
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact List.mem_cons.mpr (Or.inr (ih.mpr (Nat.le_of_lt_succ hlt)))
      · have e : i = n + 1 := Nat.le_antisymm h hge
        rw [e]; exact List.mem_cons.mpr (Or.inl rfl)

theorem pathNodes_nodup : ∀ n, (pathNodes n).Nodup
  | 0 => List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩
  | n + 1 => List.nodup_cons.mpr
      ⟨fun h => absurd (mem_pathNodes.mp h) (Nat.not_succ_le_self n), pathNodes_nodup n⟩

theorem pathPairs_supported (n : Nat) : Supported (pathNodes n) (pathPairs n) := by
  intro e he
  have := mem_pathPairs he
  exact ⟨mem_pathNodes.mpr this.2.1, mem_pathNodes.mpr this.2.2⟩

/-- **The diameter law is tight.** On the path with `n` links, the staircase above any floor
    `c` is a settled state (a sweep leaves it unchanged), every two nodes are joined by a walk
    of at most `n` steps, and the two ends differ by exactly `n`. So the bound `D` in
    `sweep_reaches_spread_le` cannot be lowered: for every `n` some schedule and some settled
    state attain it. -/
theorem diameter_law_tight (c n : Nat) :
    sweep c (pathPairs n) (stair c) = stair c ∧
    (∀ i ∈ pathNodes n, ∀ k ∈ pathNodes n, ∃ m, m ≤ n ∧ Walk (pathPairs n) i k m) ∧
    stair c n = stair c 0 + n := by
  refine ⟨?_, ?_, ?_⟩
  · exact (sweep_eq_self_iff_balanced (pathNodes_nodup n) c (pathPairs n) (pathPairs_supported n)
      (stair c) (fun i => Nat.le_add_right c i)).mpr (stair_balanced c n)
  · intro i hi k hk
    exact path_walks n (mem_pathNodes.mp hi) (mem_pathNodes.mp hk)
  · unfold stair; omega

/-- Example: five nodes in a line above a floor of 10 hold `(10, 11, 12, 13, 14)`. Nothing
    moves, and the ends differ by 4, the length of the line. -/
theorem ex_staircase :
    (pathNodes 4).map (sweep 10 (pathPairs 4) (stair 10)) = [14, 13, 12, 11, 10] := by
  decide

end CosmicCovenant.Abstract
