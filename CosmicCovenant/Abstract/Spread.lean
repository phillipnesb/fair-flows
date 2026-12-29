import CosmicCovenant.Abstract.Sweep

/-!
# Settled states on a network

A state is settled if a sweep leaves it unchanged: every scheduled pair `(u, v)` has `f u ≤ c` or
`f u ≤ f v + 1`. `Walk pairs i k n` is an `n`-step walk from `i` to `k` along scheduled pairs, each
used in its own direction, from giver to receiver. In a settled state the amounts fall by at most
one per step of a walk, as long as they stay above the floor (`Walk.spread`). So, if any two
accounts are joined by a walk of at most `D` steps, then after `E / 2` sweeps or more, `E` being
the starting excess:

* if everyone started at or above the floor, the amounts are within `D` of each other
  (`sweep_reaches_spread_le`);
* if the total is at least `|L| · (c + (D - 1))`, the same holds from any start, and everyone is
  at or above the floor (`sweep_reaches_floor_of_total`).

The first bound is attained on every network: over all settled states at or above the floor, the
largest gap `f i - f k` is the number of steps of the shortest walk from `i` to `k`; if no walk
leads there, the gap has no bound (`settled_gap_le_iff`, `diameter_law_tight`).

**Credits.** That neighbours within one unit of each other can leave a spread as large as the
diameter, and no larger, is a standard remark in discrete load balancing: Sauerwald and Sun (2012,
arXiv:1201.2715, Section 1) and Dinitz, Dolev and Kumar (2020, arXiv:2010.02486v1, Section 1). The
staircase that attains it on a path is in Kashyap, Başar and Srikant (Automatica 43, 1192, 2007,
Section 4.2). The equivalence is the case of unit lengths of the duality between shortest paths and
potentials (Schrijver, Combinatorial Optimization, 2003, Theorem 8.3). For the floor on a network
we know of no earlier source, but we have not searched for one; it follows from the spread by
counting.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Walks

variable {ι : Type u}

/-- `Walk pairs i k n`: an `n`-step walk from `i` to `k` along pairs of `pairs`, each used from its
    first member, the giver, to its second, the receiver. -/
inductive Walk (pairs : List (ι × ι)) : ι → ι → Nat → Prop
  | refl (i : ι) : Walk pairs i i 0
  | step {i j k : ι} {n : Nat} : (i, j) ∈ pairs → Walk pairs j k n → Walk pairs i k (n + 1)

/-- **Along a walk.** In a settled state, if `n` scheduled steps lead from `i` to `k`, then `i`
    holds at most `n` more than `k`, or less than `c + n`. -/
theorem Walk.spread {pairs : List (ι × ι)} {c : Nat} {f : ι → Nat}
    (hb : ∀ e ∈ pairs, f e.1 ≤ c ∨ f e.1 ≤ f e.2 + 1) {i k : ι} {n : Nat}
    (w : Walk pairs i k n) : f i ≤ f k + n ∨ f i < c + n := by
  induction w with
  | refl _ => exact Or.inl (Nat.le_add_right _ _)
  | @step i j k n hij _ ih =>
      have h1 : f i ≤ c ∨ f i ≤ f j + 1 := hb _ hij
      rcases h1 with h1 | h1
      · exact Or.inr (by omega)
      · rcases ih with h2 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)

theorem spread_le_of_walks {pairs : List (ι × ι)} {c : Nat} {f : ι → Nat}
    (hb : ∀ e ∈ pairs, f e.1 ≤ c ∨ f e.1 ≤ f e.2 + 1) {L : List ι} (hf : ∀ i ∈ L, c ≤ f i)
    {D : Nat} (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) :
    ∀ i ∈ L, ∀ k ∈ L, f i ≤ f k + D := by
  intro i hi k hk
  obtain ⟨n, hn, w⟩ := hconn i hi k hk
  have hc := hf k hk
  rcases w.spread hb with h | h <;> omega

theorem floor_of_walks {pairs : List (ι × ι)} {c : Nat} {f : ι → Nat}
    (hb : ∀ e ∈ pairs, f e.1 ≤ c ∨ f e.1 ≤ f e.2 + 1) {L : List ι} {D : Nat}
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n)
    (hT : L.length * (c + (D - 1)) ≤ sumOver L f) : ∀ i ∈ L, c ≤ f i := by
  intro k hk
  rcases Nat.lt_or_ge (f k) c with hlt | hge
  · -- Everyone can reach `k`, so nobody holds more than `c + (D - 1)`, and `k` holds less.
    exfalso
    have hall : ∀ i ∈ L, f i ≤ c + (D - 1) := by
      intro i hi
      obtain ⟨n, hn, w⟩ := hconn i hi k hk
      rcases w.spread hb with h | h <;> omega
    have := sumOver_lt_length_mul hall hk (by omega)
    omega
  · exact hge

end Walks

section Sweeps

variable {ι : Type u} [DecidableEq ι]

/-- **Spread law.** Let every account of `L` start at or above the floor, and let any two of them be
    joined by a walk of at most `D` scheduled steps. After `E / 2` sweeps or more, the amounts on
    `L` are within `D` of each other. -/
theorem sweep_reaches_spread_le {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) (hf : ∀ i ∈ L, c ≤ f i) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) {k : Nat}
    (hk : excessPotential L f / 2 ≤ k) :
    ∀ i ∈ L, ∀ j ∈ L, iter (sweep c pairs) k f i ≤ iter (sweep c pairs) k f j + D :=
  spread_le_of_walks
    ((sweep_eq_self_iff_stuck_or_close c pairs _).1 (sweep_settled_from hL c pairs hS f hk))
    (fun i hi => by
      have h1 := iter_sweep_floor c pairs k f i
      have h2 := hf i hi
      omega)
    hconn

/-- **Where there is enough, sharing reaches the floor**, from any start. Let any two accounts of
    `L` be joined by a walk of at most `D` scheduled steps, and let the total be at least
    `|L| · (c + (D - 1))`. After `E / 2` sweeps or more, every account of `L` holds at least `c` and
    the amounts are within `D` of each other. -/
theorem sweep_reaches_floor_of_total {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n)
    (hT : L.length * (c + (D - 1)) ≤ sumOver L f) {k : Nat}
    (hk : excessPotential L f / 2 ≤ k) :
    (∀ i ∈ L, c ≤ iter (sweep c pairs) k f i) ∧
      ∀ i ∈ L, ∀ j ∈ L, iter (sweep c pairs) k f i ≤ iter (sweep c pairs) k f j + D := by
  have hb := (sweep_eq_self_iff_stuck_or_close c pairs _).1
    (sweep_settled_from hL c pairs hS f hk)
  have hfloor := floor_of_walks hb hconn (by
    rw [iter_sweep_sumOver hL c pairs hS]
    exact hT)
  exact ⟨hfloor, spread_le_of_walks hb hfloor hconn⟩

end Sweeps

/-! ## The bound is attained on every network

For a target `k`, the state "`c` plus the number of steps to `k`, counted up to `D`" is settled:
along a scheduled pair the number of steps falls by at most one. -/

section Attained

variable {ι : Type u} [DecidableEq ι]

/-- Whether `k` can be reached from `x` in at most `m` scheduled steps. -/
def reaches (pairs : List (ι × ι)) (k : ι) : Nat → ι → Bool
  | 0, x => decide (x = k)
  | m + 1, x =>
      reaches pairs k m x || pairs.any (fun e => decide (e.1 = x) && reaches pairs k m e.2)

/-- The number of scheduled steps from `x` to `k`, counted up to `D`. -/
def stepsTo (pairs : List (ι × ι)) (k : ι) : Nat → ι → Nat
  | 0, _ => 0
  | m + 1, x => stepsTo pairs k m x + (if reaches pairs k m x = true then 0 else 1)

theorem reaches_succ {pairs : List (ι × ι)} {k x : ι} {m : Nat} (h : reaches pairs k m x = true) :
    reaches pairs k (m + 1) x = true := by
  unfold reaches
  rw [h, Bool.true_or]

theorem reaches_step {pairs : List (ι × ι)} {k x y : ι} (hxy : (x, y) ∈ pairs) {m : Nat}
    (h : reaches pairs k m y = true) : reaches pairs k (m + 1) x = true := by
  unfold reaches
  apply (Bool.or_eq_true _ _).mpr
  refine Or.inr (List.any_eq_true.mpr ⟨(x, y), hxy, ?_⟩)
  exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true rfl, h⟩

theorem reaches_of_walk {pairs : List (ι × ι)} {x k : ι} {n : Nat} (w : Walk pairs x k n) :
    ∀ d, reaches pairs k (n + d) x = true := by
  have h0 : reaches pairs k n x = true := by
    induction w with
    | refl i => exact decide_eq_true rfl
    | step hij _ ih => exact reaches_step hij ih
  intro d
  induction d with
  | zero => exact h0
  | succ d ih => exact reaches_succ ih

theorem walk_of_reaches (pairs : List (ι × ι)) (k : ι) : ∀ m x, reaches pairs k m x = true →
    ∃ n, n ≤ m ∧ Walk pairs x k n
  | 0, x, h => by
      have hx : x = k := of_decide_eq_true h
      rw [hx]
      exact ⟨0, Nat.le_refl _, Walk.refl _⟩
  | m + 1, x, h => by
      unfold reaches at h
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · obtain ⟨n, hn, w⟩ := walk_of_reaches pairs k m x h
        exact ⟨n, Nat.le_succ_of_le hn, w⟩
      · obtain ⟨e, he, h2⟩ := List.any_eq_true.mp h
        obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
        have hx : e.1 = x := of_decide_eq_true h3
        obtain ⟨n, hn, w⟩ := walk_of_reaches pairs k m e.2 h4
        exact ⟨n + 1, Nat.succ_le_succ hn, Walk.step (hx ▸ he) w⟩

theorem stepsTo_self (pairs : List (ι × ι)) (k : ι) : ∀ D, stepsTo pairs k D k = 0
  | 0 => rfl
  | D + 1 => by
      unfold stepsTo
      have h : reaches pairs k D k = true := by
        have := reaches_of_walk (Walk.refl (pairs := pairs) k) D
        rwa [Nat.zero_add] at this
      rw [stepsTo_self pairs k D, if_pos' h]

theorem stepsTo_step (pairs : List (ι × ι)) (k : ι) {x y : ι} (hxy : (x, y) ∈ pairs) :
    ∀ D, stepsTo pairs k (D + 1) x ≤ stepsTo pairs k D y + 1
  | 0 => by
      show 0 + (if reaches pairs k 0 x = true then 0 else 1) ≤ 0 + 1
      split <;> omega
  | D + 1 => by
      have ih := stepsTo_step pairs k hxy D
      show stepsTo pairs k (D + 1) x + (if reaches pairs k (D + 1) x = true then 0 else 1) ≤
        stepsTo pairs k D y + (if reaches pairs k D y = true then 0 else 1) + 1
      by_cases hy : reaches pairs k D y = true
      · rw [if_pos' hy, if_pos' (reaches_step hxy hy)]
        omega
      · rw [if_neg' hy]
        split <;> omega

theorem stepsTo_far (pairs : List (ι × ι)) (k x : ι) : ∀ D,
    (∀ n, Walk pairs x k n → D ≤ n) → stepsTo pairs k D x = D
  | 0, _ => rfl
  | D + 1, h => by
      unfold stepsTo
      rw [stepsTo_far pairs k x D (fun n w => Nat.le_of_succ_le (h n w)), if_neg']
      intro hr
      obtain ⟨n, hn, w⟩ := walk_of_reaches pairs k D x hr
      have := h n w
      omega

/-- **The spread law is attained on every network.** If no walk from `i` to `k` has fewer than `D`
    steps, some state at or above the floor is settled and has `i` holding exactly `D` more than
    `k`. -/
theorem diameter_law_tight (c : Nat) (pairs : List (ι × ι)) {i k : ι} {D : Nat}
    (hfar : ∀ n, Walk pairs i k n → D ≤ n) :
    ∃ g : ι → Nat, (∀ x, c ≤ g x) ∧ sweep c pairs g = g ∧ g i = g k + D := by
  refine ⟨fun x => c + stepsTo pairs k D x, fun x => Nat.le_add_right _ _, ?_, ?_⟩
  · refine (sweep_eq_self_iff_stuck_or_close c pairs _).2 (fun e he => Or.inr ?_)
    have h1 : stepsTo pairs k (D + 1) e.1 ≤ stepsTo pairs k D e.2 + 1 := stepsTo_step pairs k he D
    have h2 : stepsTo pairs k D e.1 ≤ stepsTo pairs k (D + 1) e.1 := Nat.le_add_right _ _
    show c + stepsTo pairs k D e.1 ≤ c + stepsTo pairs k D e.2 + 1
    omega
  · show c + stepsTo pairs k D i = c + stepsTo pairs k D k + D
    rw [stepsTo_far pairs k i D hfar, stepsTo_self, Nat.add_zero]

/-- **The spread law as an equivalence.** The bound `g i ≤ g k + D` holds in every settled state `g`
    at or above the floor if and only if some walk of at most `D` scheduled steps leads from `i`
    to `k`. -/
theorem settled_gap_le_iff (c : Nat) (pairs : List (ι × ι)) (i k : ι) (D : Nat) :
    (∀ g : ι → Nat, (∀ x, c ≤ g x) → sweep c pairs g = g → g i ≤ g k + D) ↔
      ∃ n, n ≤ D ∧ Walk pairs i k n := by
  constructor
  · intro h
    by_cases hr : reaches pairs k D i = true
    · exact walk_of_reaches pairs k D i hr
    · exfalso
      obtain ⟨g, hg, hfix, hgap⟩ := diameter_law_tight c pairs (i := i) (k := k) (D := D + 1)
        (fun n w => by
          rcases Nat.lt_or_ge D n with hlt | hge
          · exact hlt
          · have hw := reaches_of_walk w (D - n)
            rw [Nat.add_sub_cancel' hge] at hw
            exact absurd hw hr)
      have := h g hg hfix
      omega
  · rintro ⟨n, hn, w⟩ g hg hfix
    have hc := hg k
    rcases w.spread ((sweep_eq_self_iff_stuck_or_close c pairs g).1 hfix) with h | h <;> omega

end Attained

-- Five accounts in a line, each link scheduled both ways, floor 10. The amounts 10, …, 14 are
-- settled, and the ends differ by 4, the length of the line.
example : [0, 1, 2, 3, 4].map
    (sweep 10 [((0 : Nat), 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)]
      (fun i => 10 + i)) = [10, 11, 12, 13, 14] := by decide

end CosmicCovenant.Abstract
