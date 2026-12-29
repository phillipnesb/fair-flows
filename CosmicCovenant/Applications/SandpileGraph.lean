import CosmicCovenant.Applications.Sandpile

/-!
# The pile settles one way on any graph (Part X, continued)

`Sandpile.lean` proves for square grids that a pile settles one way. That argument does not need
a grid. Here it is again for chips on any set of sites, finite or not. A site `v` may fire when it
holds `need v` chips; it pays them, and every other site `x` gets `give v x` chips. For the grid,
take its cells as sites, `need v = 4`, and `give v x = 1` if `v` and `x` share an edge, else 0.

* **Order does not matter.** Where a list of firings ends depends only on how often each site
  fires (`run_eq_of_count`).
* **Least action.** No legal run fires any site more often than a list of firings, legal or not,
  that leaves every site with fewer chips than it needs (`least_action`).
* **One way to settle.** Two legal runs that settle the same chips fire every site equally often
  and end alike (`stabilization_unique`).

Whether chips settle at all depends on the graph, and nothing is claimed about it here.

**Credits.** The mathematics is known. That there is one way to settle was shown by Björner, Lovász
and Shor (European J. Combin. 12, 283, 1991) for graphs and by Björner and Lovász (J. Algebraic
Combin. 1, 305, 1992) for directed graphs; it is Lemma 2.2 of Holroyd, Levine, Mészáros, Peres,
Propp and Wilson (2008, arXiv:0801.3306). There a site needs as many chips as it has outgoing
edges. Closest to this file, where `need` and `give` are not tied to each other, is Gabrielov
("Asymmetric Abelian avalanches and sandpiles", preprint, 1994): for finitely many sites and any
thresholds, his Lemma 1.1 is least action against illegal firings and his Theorem 1.2 is the one
way to settle. Bond and Levine (2016, arXiv:1309.3445, Lemma 4.3) prove least action for abelian
networks, finite or infinite, which include models of this kind. Fey, Levine and Peres (2010,
arXiv:0901.3805, Lemma 2.3) have it on the infinite grid.

Bou-Rabee's `laplacian-growth-lean` (github.com/nitromannitol/laplacian-growth-lean, Lean 4 with
Mathlib) has machine-checked proofs of least action and of the one way to settle for directed
graphs with finite out-degrees, where a site needs one chip for each outgoing edge. The proofs here
use no library beyond core Lean, and not the axiom of choice.
-/

universe u

namespace CosmicCovenant.Sandpile.Graph

/-- What a site pays when it fires, and how many chips each other site gets. -/
structure ChipFiring (V : Type u) where
  need : V → Int
  give : V → V → Nat

variable {V : Type u} [DecidableEq V] (G : ChipFiring V)

/-- Site `v` fires. Chips are whole numbers and may fall below zero, so any site can fire. -/
def fire (v : V) (z : V → Int) : V → Int :=
  fun x => if x = v then z x - G.need v else z x + G.give v x

/-- Fire the listed sites in order. -/
def run : List V → (V → Int) → V → Int
  | [], z => z
  | v :: t, z => run t (fire G v z)

/-- Each listed site holds what it needs when its turn comes. -/
def Legal : List V → (V → Int) → Prop
  | [], _ => True
  | v :: t, z => G.need v ≤ z v ∧ Legal t (fire G v z)

/-- Every site holds fewer chips than it needs to fire. -/
def IsStable (z : V → Int) : Prop := ∀ v, z v < G.need v

/-- How often the site `x` is listed. -/
def count (x : V) : List V → Nat
  | [] => 0
  | v :: t => (if x = v then 1 else 0) + count x t

/- The list without its first `v`. -/
def dropFirst (v : V) : List V → List V
  | [] => []
  | w :: t => if v = w then t else w :: dropFirst v t

theorem fire_comm (v w : V) (z : V → Int) : fire G v (fire G w z) = fire G w (fire G v z) := by
  funext x
  simp only [fire]
  by_cases h1 : x = v
  · by_cases h2 : x = w
    · rw [← h1, ← h2]
    · rw [ifP h1, ifN h2, ifN h2, ifP h1]; omega
  · by_cases h2 : x = w
    · rw [ifN h1, ifP h2, ifP h2, ifN h1]; omega
    · rw [ifN h1, ifN h2, ifN h2, ifN h1]; omega

theorem count_head (v : V) (t : List V) : count v (v :: t) = count v t + 1 := by
  show (if v = v then 1 else 0) + count v t = count v t + 1
  rw [ifP rfl, Nat.add_comm]

theorem count_skip {v w : V} (e : ¬ v = w) (t : List V) : count v (w :: t) = count v t := by
  show (if v = w then 1 else 0) + count v t = count v t
  rw [ifN e, Nat.zero_add]

theorem dropFirst_head (v : V) (t : List V) : dropFirst v (v :: t) = t := ifP rfl

theorem dropFirst_skip {v w : V} (e : ¬ v = w) (t : List V) :
    dropFirst v (w :: t) = w :: dropFirst v t := ifN e

theorem count_dropFirst (v x : V) : ∀ t : List V, 1 ≤ count v t →
    count x t = count x (dropFirst v t) + (if x = v then 1 else 0)
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | w :: t, h => by
    by_cases e : v = w
    · subst e
      rw [dropFirst_head]; exact Nat.add_comm _ _
    · rw [count_skip e] at h
      rw [dropFirst_skip e]
      show _ + count x t = _ + count x (dropFirst v t) + _
      rw [count_dropFirst v x t h, Nat.add_assoc]

theorem run_dropFirst (v : V) : ∀ (t : List V) (z : V → Int), 1 ≤ count v t →
    run G (dropFirst v t) (fire G v z) = run G t z
  | [], _, h => absurd h (Nat.not_succ_le_zero 0)
  | w :: t, z, h => by
    by_cases e : v = w
    · subst e
      rw [dropFirst_head]; rfl
    · rw [count_skip e] at h
      rw [dropFirst_skip e]
      show run G (dropFirst v t) (fire G w (fire G v z)) = run G t (fire G w z)
      rw [fire_comm, run_dropFirst v t _ h]

/-- **Order does not matter.** Two lists that fire every site equally often, legally or not, lead
from the same chips to the same chips. -/
theorem run_eq_of_count : ∀ (s t : List V) (z : V → Int), (∀ x, count x s = count x t) →
    run G s z = run G t z
  | [], [], _, _ => rfl
  | [], w :: t, _, h => absurd ((h w).trans (count_head w t)).symm (Nat.succ_ne_zero _)
  | v :: s, t, z, h => by
    have h1 : 1 ≤ count v t := by rw [← h v, count_head]; exact Nat.le_add_left _ _
    rw [← run_dropFirst G v t z h1]
    refine run_eq_of_count s _ _ (fun x => ?_)
    have h2 := count_dropFirst v x t h1
    have h3 : (if x = v then 1 else 0) + count x s = count x t := h x
    omega

theorem untouched_ge (v : V) : ∀ (t : List V) (z : V → Int), count v t = 0 → z v ≤ run G t z v
  | [], _, _ => Int.le_refl _
  | w :: t, z, h => by
    by_cases e : v = w
    · subst e
      exact absurd ((count_head v t).symm.trans h) (Nat.succ_ne_zero _)
    · rw [count_skip e] at h
      have h1 : fire G w z v = z v + G.give w v := ifN e
      have h2 : fire G w z v ≤ run G (w :: t) z v := untouched_ge v t _ h
      omega

/-- **Least action.** If the firings listed in `t`, legal or not, leave every site with fewer chips
than it needs, then no legal run fires any site more often than `t` does. -/
theorem least_action : ∀ (s t : List V) (z : V → Int), Legal G s z → IsStable G (run G t z) →
    ∀ x, count x s ≤ count x t
  | [], _, _, _, _ => fun _ => Nat.zero_le _
  | v :: s, t, z, hs, ht => fun x => by
    have h1 : 1 ≤ count v t := by
      rcases Nat.eq_zero_or_pos (count v t) with h0 | hpos
      · have h2 := untouched_ge G v t z h0
        have h3 := ht v
        have h4 := hs.1
        omega
      · exact hpos
    have h2 := least_action s (dropFirst v t) (fire G v z) hs.2
      (by rw [run_dropFirst G v t z h1]; exact ht) x
    have h3 := count_dropFirst v x t h1
    show (if x = v then 1 else 0) + count x s ≤ count x t
    omega

/-- **One way to settle.** Two legal runs that settle the same chips fire every site equally often
and end alike. -/
theorem stabilization_unique (s t : List V) (z : V → Int)
    (hs : Legal G s z) (hss : IsStable G (run G s z))
    (ht : Legal G t z) (hts : IsStable G (run G t z)) :
    (∀ x, count x s = count x t) ∧ run G s z = run G t z := by
  have h : ∀ x, count x s = count x t := fun x =>
    Nat.le_antisymm (least_action G s t z hs hts x) (least_action G t s z ht hss x)
  exact ⟨h, run_eq_of_count G s t z h⟩

end CosmicCovenant.Sandpile.Graph
