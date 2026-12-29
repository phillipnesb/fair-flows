import CosmicCovenant.Applications.SandpileRecurrence

/-!
# What it takes to get the same pile back (Part X, continued)

Add grains to a pile on the `N × N` grid and let cells topple. If the grid then holds what it held
before, either nothing was added or at least `4 N` grains were (`returns_gain`). So one added grain
never gives the same pile back (`one_grain_never_returns`, `stabilize_add_grain_ne`). The bound is
reached for every `N`: the full pile comes back after `4 N` grains, one for each side of a cell that
lies on the edge of the grid (`full_returns`).

**The proof in short.** If the pile comes back, every cell has given what it received. A cell that
never toppled gave nothing, so its neighbours never toppled either, and so on: no cell toppled, or
every cell did. In the first case nothing was added. In the second every cell on the edge sent a
grain over each of its open sides, `4 N` in all, and as many must have been added.

**Credits.** We did not find this stated; it is a short step from Lemmas 2.17 and 4.1 of Holroyd,
Levine, Mészáros, Peres, Propp and Wilson (2008, arXiv:0801.3306), at least for recurrent piles.
Here the pile need not be recurrent, nor stable.
-/

namespace CosmicCovenant.Sandpile

theorem sumAlong_eq_gridSum {N : Nat} (g : Nat → Nat → Nat) :
    ∀ {t : List (Nat × Nat)} {z : Pile}, Legal N t z →
      sumAlong g t = gridSum N (fun i j => countSite t i j * g i j)
  | [], _, _ => by
      show 0 = gridSum N (fun i j => 0 * g i j)
      rw [gridSum_congr (g := fun _ _ => 0) (fun i j _ => Nat.zero_mul (g i j))]
      exact ((sumRange_congr N (fun _ _ => sumRange_zero N)).trans (sumRange_zero N)).symm
  | (r, c) :: t, z, h => by
      show g r c + sumAlong g t = _
      have e : gridSum N (fun i j => if i = r ∧ j = c then g r c else 0) = g r c :=
        (gridSum_single N r c (g r c)).trans (ifP h.1)
      rw [sumAlong_eq_gridSum g h.2.2, ← e, ← gridSum_add]
      refine gridSum_congr (fun i j _ => ?_)
      show _ = ((if i = r ∧ j = c then 1 else 0) + countSite t i j) * g i j
      rw [Nat.add_mul]
      by_cases hij : i = r ∧ j = c
      · rw [ifP hij, ifP hij, hij.1, hij.2, Nat.one_mul]
      · rw [ifN hij, ifN hij, Nat.zero_mul]

theorem gridSum_mono {N : Nat} {f g : Nat → Nat → Nat} (h : ∀ r c, OnGrid N r c → f r c ≤ g r c) :
    gridSum N f ≤ gridSum N g := by
  have one : ∀ {f g : Nat → Nat}, (∀ x, 1 ≤ x ∧ x ≤ N → f x ≤ g x) → sumRange N f ≤ sumRange N g :=
    fun h => Nat.le_trans (sumRange_le_mul 1 N (fun x hx => by rw [Nat.one_mul]; exact h x hx))
      (Nat.le_of_eq (Nat.one_mul _))
  exact one (fun r hr => one (fun c hc => h r c ⟨hr, hc⟩))

/-- The number of sides of cells that lie on the edge of the grid is `4 N`. -/
theorem totalGrains_edgeGrains (N : Nat) : totalGrains N (edgeGrains N) = 4 * N := by
  have e1 : ∀ k, 1 ≤ k ∧ k ≤ N → sumRange N (fun x => if x = k then 1 else 0) = 1 := fun k hk =>
    (sumRange_single k 1 N).trans (ifP hk)
  have ec : ∀ n v, sumRange n (fun _ => v) = n * v := by
    intro n v
    induction n with
    | zero => exact (Nat.zero_mul v).symm
    | succ n ih => show sumRange n (fun _ => v) + v = _; rw [ih, Nat.succ_mul]
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · rw [h0]; rfl
  · have row : ∀ r, 1 ≤ r ∧ r ≤ N → sumRange N (fun c => edgeGrains N r c) =
        N * (if r = 1 then 1 else 0) + N * (if r = N then 1 else 0) + 2 := by
      intro r hr
      have e : ∀ c, 1 ≤ c ∧ c ≤ N → edgeGrains N r c = (if r = 1 then 1 else 0) +
          (if r = N then 1 else 0) + (if c = 1 then 1 else 0) + (if c = N then 1 else 0) :=
        fun c hc => ifP ⟨hr, hc⟩
      rw [sumRange_congr N e, sumRange_add, sumRange_add, sumRange_add, ec, ec,
        e1 1 ⟨Nat.le_refl 1, hN⟩, e1 N ⟨hN, Nat.le_refl N⟩]
    have mul : ∀ n (f : Nat → Nat), sumRange n (fun x => N * f x) = N * sumRange n f := by
      intro n f
      induction n with
      | zero => rfl
      | succ n ih =>
        show sumRange n (fun x => N * f x) + N * f (n + 1) = _
        rw [ih, ← Nat.mul_add]; rfl
    show sumRange N (fun r => sumRange N (fun c => edgeGrains N r c)) = _
    rw [sumRange_congr N row, sumRange_add, sumRange_add, mul N (fun r => if r = 1 then 1 else 0),
      mul N (fun r => if r = N then 1 else 0), ec, e1 1 ⟨Nat.le_refl 1, hN⟩,
      e1 N ⟨hN, Nat.le_refl N⟩]
    omega

-- If no cell topples less than its neighbours together require, one cell that topples makes all do.
theorem all_or_none {N : Nat} {u : Pile} (h : ∀ i j, OnGrid N i j → nbrSum u i j ≤ 4 * u i j)
    {a b : Nat} (hab : OnGrid N a b) (hu : 1 ≤ u a b) : ∀ i j, OnGrid N i j → 1 ≤ u i j := by
  have nb : ∀ i j, OnGrid N i j →
      u (i - 1) j + u (i + 1) j + u i (j - 1) + u i (j + 1) ≤ 4 * u i j := h
  have up : ∀ a, OnGrid N a b → 1 ≤ u a b → 1 ≤ u 1 b := by
    intro a
    induction a with
    | zero => exact fun h0 _ => absurd h0.1.1 (Nat.not_succ_le_zero 0)
    | succ a ih =>
      intro ha hp
      rcases Nat.eq_zero_or_pos a with e | e
      · rw [e] at hp; exact hp
      · have ha' : OnGrid N a b := ⟨⟨e, Nat.le_of_succ_le ha.1.2⟩, ha.2⟩
        have := nb a b ha'
        exact ih ha' (by omega)
  have left : ∀ b, OnGrid N 1 b → 1 ≤ u 1 b → 1 ≤ u 1 1 := by
    intro b
    induction b with
    | zero => exact fun h0 _ => absurd h0.2.1 (Nat.not_succ_le_zero 0)
    | succ b ih =>
      intro hb hp
      rcases Nat.eq_zero_or_pos b with e | e
      · rw [e] at hp; exact hp
      · have hb' : OnGrid N 1 b := ⟨hb.1, ⟨e, Nat.le_of_succ_le hb.2.2⟩⟩
        have := nb 1 b hb'
        exact ih hb' (by omega)
  have hN : 1 ≤ N := Nat.le_trans hab.1.1 hab.1.2
  have h11 := left b ⟨⟨Nat.le_refl 1, hN⟩, hab.2⟩ (up a hab hu)
  have right : ∀ j, OnGrid N 1 (j + 1) → 1 ≤ u 1 (j + 1) := by
    intro j
    induction j with
    | zero => exact fun _ => h11
    | succ j ih =>
      intro hj
      have hj' : OnGrid N 1 (j + 1) := ⟨hj.1, ⟨Nat.succ_pos j, Nat.le_of_succ_le hj.2.2⟩⟩
      have h1 := ih hj'
      have h2 := nb 1 (j + 1 + 1) hj
      have e : j + 1 + 1 - 1 = j + 1 := rfl
      rw [e] at h2
      omega
  have down : ∀ i j, OnGrid N (i + 1) (j + 1) → 1 ≤ u (i + 1) (j + 1) := by
    intro i
    induction i with
    | zero => exact fun j hj => right j hj
    | succ i ih =>
      intro j hj
      have h1 := ih j ⟨⟨Nat.succ_pos i, Nat.le_of_succ_le hj.1.2⟩, hj.2⟩
      have h2 := nb (i + 1 + 1) (j + 1) hj
      have e : i + 1 + 1 - 1 = i + 1 := rfl
      rw [e] at h2
      omega
  intro i j hij
  have := down (i - 1) (j - 1)
  rw [Nat.sub_add_cancel hij.1.1, Nat.sub_add_cancel hij.2.1] at this
  exact this hij

/-- **What comes back unchanged gained nothing, or at least `4 N` grains.** Here `w` is what is
    added to the pile `z`, and a legal run then leaves on the grid what `z` had there. -/
theorem returns_gain {N : Nat} {z w : Pile} {s : List (Nat × Nat)} (hs : Legal N s (z + w))
    (back : ∀ r c, OnGrid N r c → runTopples N s (z + w) r c = z r c) :
    totalGrains N w = 0 ∨ 4 * N ≤ totalGrains N w := by
  have gain : sumAlong (edgeGrains N) s = totalGrains N w := by
    have h1 := grain_ledger hs
    have h2 : totalGrains N (runTopples N s (z + w)) = totalGrains N z := gridSum_congr back
    have h3 : totalGrains N (z + w) = totalGrains N z + totalGrains N w := gridSum_add N z w
    omega
  cases s with
  | nil => exact Or.inl gain.symm
  | cons p t =>
    obtain ⟨a, b⟩ := p
    have flow : ∀ i j, OnGrid N i j →
        nbrSum (countSite ((a, b) :: t)) i j ≤ 4 * countSite ((a, b) :: t) i j := fun i j hij => by
      have h1 := run_ledger hij hs
      have h2 := back i j hij
      have h3 : (z + w) i j = z i j + w i j := rfl
      omega
    have all := all_or_none flow hs.1 (by rw [count_head]; exact Nat.succ_pos _)
    refine Or.inr ?_
    rw [← gain, sumAlong_eq_gridSum _ hs, ← totalGrains_edgeGrains N]
    exact gridSum_mono (fun r c h => Nat.le_mul_of_pos_left _ (all r c h))

/-- **One added grain never gives the same pile back**, whatever legal run follows. -/
theorem one_grain_never_returns {N p q : Nat} (hpq : OnGrid N p q) {z : Pile}
    {s : List (Nat × Nat)} (hs : Legal N s (z + grain p q)) :
    ¬ ∀ r c, OnGrid N r c → runTopples N s (z + grain p q) r c = z r c := by
  intro back
  have h1 : totalGrains N (grain p q) = 1 := (gridSum_single N p q 1).trans (ifP hpq)
  have h2 := returns_gain hs back
  have h3 : 1 ≤ N := Nat.le_trans hpq.1.1 hpq.1.2
  rw [h1] at h2
  omega

/-- Add one grain, let the pile settle, and it is not the pile it was. -/
theorem stabilize_add_grain_ne {N p q : Nat} (hpq : OnGrid N p q) (z : Pile) :
    stabilize N (z + grain p q) ≠ z := fun e =>
  one_grain_never_returns hpq (stabilize_sound N (z + grain p q)).1
    (fun r c _ => congrFun (congrFun e r) c)

/-- **`4 N` grains can give the same pile back, on every grid**: the full pile does so after one
    grain for each side of a cell that lies on the edge. -/
theorem full_returns (N : Nat) :
    stabilize N (flat N 3 + edgeGrains N) = flat N 3 ∧ totalGrains N (edgeGrains N) = 4 * N :=
  ⟨full_passes N, totalGrains_edgeGrains N⟩

end CosmicCovenant.Sandpile
