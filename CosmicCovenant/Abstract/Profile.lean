import CosmicCovenant.Abstract.Sweep

/-!
# Outcome profile and minimal potential on complete schedules

A schedule is **complete** on `L` if it contains every ordered pair of distinct listed
indices. Write `S = Σ f` and `n = |L|`.

* A state whose values are pairwise within one unit takes only the values `S / n` and
  `S / n + 1`, with exactly `S % n` indices at the upper value (`profile_of_close`).
* Such a state minimises `Σ f²` among all states with the same total
  (`sqSumOver_le_of_profile`, via the bracket inequality `(2q+1)x ≤ x² + q(q+1)`).
* The number of indices holding any value `v` is a function of `(n, S, v)` alone
  (`countVal_eq`). Fixed points of complete schedules therefore have the same profile
  whatever the order of the schedule or the labelling of indices.
-/

universe u

namespace CosmicCovenant.Abstract

section Profile

variable {ι : Type u}

/-- The schedule contains every ordered pair of distinct indices of `L`. -/
def Complete (L : List ι) (pairs : List (ι × ι)) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (i, j) ∈ pairs

/-- Number of indices of `L` at which `f` takes the value `v`. -/
def countVal (L : List ι) (f : ι → Nat) (v : Nat) : Nat :=
  sumOver L (fun i => if f i = v then 1 else 0)

theorem exists_min (f : ι → Nat) : ∀ L : List ι, L ≠ [] → ∃ i0 ∈ L, ∀ i ∈ L, f i0 ≤ f i
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons.mpr (Or.inl rfl), fun i hi => by
      rcases List.mem_cons.mp hi with rfl | h
      · exact Nat.le_refl _
      · exact nomatch h⟩
  | x :: y :: ys, _ => by
      obtain ⟨m, hm, hmin⟩ := exists_min f (y :: ys) (List.cons_ne_nil y ys)
      by_cases hx : f x ≤ f m
      · refine ⟨x, List.mem_cons.mpr (Or.inl rfl), fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | h
        · exact Nat.le_refl _
        · exact Nat.le_trans hx (hmin i h)
      · refine ⟨m, List.mem_cons.mpr (Or.inr hm), fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | h
        · exact Nat.le_of_lt (Nat.lt_of_not_le hx)
        · exact hmin i h

theorem length_pos_of_ne_nil : ∀ {L : List ι}, L ≠ [] → 0 < L.length
  | [], h => absurd rfl h
  | _ :: _, _ => Nat.succ_pos _

theorem le_sumOver_of_mem (g : ι → Nat) : ∀ {L : List ι} {i : ι}, i ∈ L → g i ≤ sumOver L g
  | [], _, h => nomatch h
  | x :: rest, i, h => by
      rw [sumOver_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_add_right _ _
      · have := le_sumOver_of_mem g h'
        omega

theorem sumOver_le_length (g : ι → Nat) : ∀ L : List ι, (∀ i ∈ L, g i ≤ 1) →
    sumOver L g ≤ L.length
  | [], _ => Nat.le_refl 0
  | x :: rest, hg => by
      rw [sumOver_cons, List.length_cons]
      have h1 := hg x (List.mem_cons.mpr (Or.inl rfl))
      have h2 := sumOver_le_length g rest (fun i hi => hg i (List.mem_cons.mpr (Or.inr hi)))
      omega

theorem sumOver_lt_length (g : ι → Nat) : ∀ L : List ι, (∀ i ∈ L, g i ≤ 1) →
    ∀ i0 ∈ L, g i0 = 0 → sumOver L g < L.length
  | [], _, _, h, _ => nomatch h
  | x :: rest, hg, i0, hi0, h0 => by
      rw [sumOver_cons, List.length_cons]
      have hrest : ∀ i ∈ rest, g i ≤ 1 := fun i hi => hg i (List.mem_cons.mpr (Or.inr hi))
      rcases List.mem_cons.mp hi0 with rfl | h'
      · have := sumOver_le_length g rest hrest
        omega
      · have := sumOver_lt_length g rest hrest i0 h' h0
        have := hg x (List.mem_cons.mpr (Or.inl rfl))
        omega

/-- **Profile.** If the values on a nonempty `L` are pairwise within one unit, every value is
    `S / n` or `S / n + 1`, and the total excess over `S / n` is `S % n`. -/
theorem profile_of_close (f : ι → Nat) (L : List ι) (hne : L ≠ [])
    (hclose : ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + 1) :
    (∀ i ∈ L, f i = sumOver L f / L.length ∨ f i = sumOver L f / L.length + 1) ∧
      sumOver L (fun i => f i - sumOver L f / L.length) = sumOver L f % L.length := by
  obtain ⟨i0, hi0, hmin⟩ := exists_min f L hne
  have hn := length_pos_of_ne_nil hne
  have hS : sumOver L f = L.length * f i0 + sumOver L (fun i => f i - f i0) := by
    have h : sumOver L f = sumOver L (fun i => f i0 + (f i - f i0)) :=
      sumOver_congr L (fun i hi => by have := hmin i hi; omega)
    rw [h, sumOver_add, sumOver_const]
  have hr : sumOver L (fun i => f i - f i0) < L.length :=
    sumOver_lt_length _ L (fun i hi => by have := hclose i hi i0 hi0; omega) i0 hi0
      (Nat.sub_self _)
  have hq : sumOver L f / L.length = f i0 := by
    rw [hS, Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hrem : sumOver L f % L.length = sumOver L (fun i => f i - f i0) := by
    rw [hS, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hq, hrem]
  refine ⟨fun i hi => ?_, rfl⟩
  have h1 := hmin i hi
  have h2 := hclose i hi i0 hi0
  rcases Nat.lt_or_ge (f i0) (f i) with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- **Counts.** If every value is `q` or `q + 1` and the total excess over `q` is `r`, then
    exactly `r` indices hold `q + 1`, exactly `n - r` hold `q`, and none holds anything else. -/
theorem countVal_eq (f : ι → Nat) (L : List ι) (q : Nat)
    (hvals : ∀ i ∈ L, f i = q ∨ f i = q + 1) (v : Nat) :
    countVal L f v =
      if v = q + 1 then sumOver L (fun i => f i - q)
      else if v = q then L.length - sumOver L (fun i => f i - q)
      else 0 := by
  unfold countVal
  by_cases hv1 : v = q + 1
  · rw [if_pos' hv1]
    apply sumOver_congr
    intro i hi
    rcases hvals i hi with h | h <;> (rw [h]; split <;> omega)
  · rw [if_neg' hv1]
    by_cases hv0 : v = q
    · rw [if_pos' hv0]
      have hsum : sumOver L (fun i => (if f i = v then 1 else 0) + (f i - q)) =
          sumOver L (fun _ => 1) := by
        apply sumOver_congr
        intro i hi
        rcases hvals i hi with h | h <;> (rw [h]; split <;> omega)
      rw [sumOver_add, sumOver_const, Nat.mul_one] at hsum
      omega
    · rw [if_neg' hv0]
      have h : sumOver L (fun i => if f i = v then 1 else 0) = sumOver L (fun _ => 0) := by
        apply sumOver_congr
        intro i hi
        rcases hvals i hi with h | h <;> (rw [h]; split <;> omega)
      rw [h, sumOver_zero]

/-- Summed bracket inequality: `(2q+1) Σ g ≤ Σ g² + n q(q+1)` for every `g`. -/
theorem bracket_sumOver_le (q : Nat) (g : ι → Nat) : ∀ L : List ι,
    (2 * q + 1) * sumOver L g ≤ sqSumOver L g + L.length * (q * (q + 1))
  | [] => by
      show (2 * q + 1) * 0 ≤ 0 + 0 * (q * (q + 1))
      omega
  | y :: L => by
      rw [sumOver_cons, sqSumOver_cons, List.length_cons, Nat.mul_add (2 * q + 1),
        Nat.add_mul L.length 1, Nat.one_mul]
      have ih := bracket_sumOver_le q g L
      have hb := bracket_le q (g y)
      omega

/-- ... with equality when every value is `q` or `q + 1`. -/
theorem bracket_sumOver_eq (q : Nat) (f : ι → Nat) : ∀ L : List ι,
    (∀ i ∈ L, f i = q ∨ f i = q + 1) →
    (2 * q + 1) * sumOver L f = sqSumOver L f + L.length * (q * (q + 1))
  | [], _ => by
      show (2 * q + 1) * 0 = 0 + 0 * (q * (q + 1))
      omega
  | y :: L, hvals => by
      rw [sumOver_cons, sqSumOver_cons, List.length_cons, Nat.mul_add (2 * q + 1),
        Nat.add_mul L.length 1, Nat.one_mul]
      have ih := bracket_sumOver_eq q f L (fun i hi => hvals i (List.mem_cons.mpr (Or.inr hi)))
      have hb := bracket_eq q (f y) (hvals y (List.mem_cons.mpr (Or.inl rfl)))
      omega

/-- **Minimality.** A state with values in `{q, q + 1}` has the least `Σ f²` among all states
    with the same total. -/
theorem sqSumOver_le_of_profile (q : Nat) (f g : ι → Nat) (L : List ι)
    (hvals : ∀ i ∈ L, f i = q ∨ f i = q + 1) (hsum : sumOver L g = sumOver L f) :
    sqSumOver L f ≤ sqSumOver L g := by
  have h1 := bracket_sumOver_eq q f L hvals
  have h2 := bracket_sumOver_le q g L
  rw [hsum] at h2
  omega

variable [DecidableEq ι]

theorem close_of_complete {L : List ι} {pairs : List (ι × ι)} (hC : Complete L pairs)
    {f : ι → Nat} (hb : ∀ e ∈ pairs, f e.1 ≤ f e.2 + 1) :
    ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + 1 := by
  intro i hi j hj
  by_cases hij : i = j
  · rw [hij]
    exact Nat.le_succ _
  · exact hb (i, j) (hC i hi j hj hij)

/-- **Outcome profile.** Iterated sweeps over a complete schedule reach, within half the excess
    potential, a state that takes only the values `S / n` and `S / n + 1` (exactly `S % n`
    indices at the upper value) and minimises `Σ f²` among states with the same total. The
    values `S = Σ f` and `n = |L|` do not depend on the order of the schedule or on the
    labelling of indices, so neither does this profile. -/
theorem sweep_reaches_profile {L : List ι} (hL : L.Nodup) (hne : L ≠ []) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (hC : Complete L pairs) (f : ι → Nat)
    (hf : ∀ i, c ≤ f i) :
    ∃ k, k ≤ excessPotential L f / 2 ∧
      (∀ i ∈ L, iter (sweep c pairs) k f i = sumOver L f / L.length ∨
        iter (sweep c pairs) k f i = sumOver L f / L.length + 1) ∧
      sumOver L (fun i => iter (sweep c pairs) k f i - sumOver L f / L.length) =
        sumOver L f % L.length ∧
      ∀ g : ι → Nat, sumOver L g = sumOver L f →
        sqSumOver L (iter (sweep c pairs) k f) ≤ sqSumOver L g := by
  obtain ⟨k, hk, hfix⟩ := sweep_stabilises_excess hL c pairs hS f
  have hfk := iter_preserves (sweep c pairs) (fun g => ∀ i, c ≤ g i)
    (sweep_lower_bound c pairs) k f hf
  have hsumk : sumOver L (iter (sweep c pairs) k f) = sumOver L f :=
    iter_conserves (sweep c pairs) (sumOver L) (sweep_sumOver hL c pairs hS) k f
  have hbal := (sweep_eq_self_iff_balanced hL c pairs hS _ hfk).1 hfix
  have hprof := profile_of_close _ L hne (close_of_complete hC hbal)
  rw [hsumk] at hprof
  refine ⟨k, hk, hprof.1, hprof.2, fun g hg => ?_⟩
  exact sqSumOver_le_of_profile _ _ g L hprof.1 (hg.trans hsumk.symm)

end Profile

end CosmicCovenant.Abstract
