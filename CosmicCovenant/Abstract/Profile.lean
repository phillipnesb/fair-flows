import CosmicCovenant.Abstract.Schedules
import CosmicCovenant.Abstract.Spread

/-!
# Where a complete schedule ends

A schedule is **complete** on `L` if it contains every ordered pair of distinct accounts of `L`.
Write `S` for the total on `L`, `n` for the number of accounts, and `E` for the starting excess.
On a complete schedule, from any start:

* if `n · c ≤ S`, then after `E / 2` sweeps or more each account holds `S / n` or `S / n + 1`, and
  exactly `S % n` of them hold the larger amount (`sweep_reaches_profile`). The counts are the same
  if the pairs come up in any other order, as long as each keeps coming back
  (`recurrent_run_reaches_profile`);
* if `S < n · c`, everyone ends at or below `c` (`sweep_short_total`);
* so sharing alone brings everyone to the floor exactly when `n · c ≤ S`
  (`sweep_reaches_floor_iff`).

How many accounts end with the larger amount depends on `S` and `n` alone, not on the order of the
schedule or the names of the accounts. Which accounts do can depend on the order.

The states whose amounts are pairwise within one unit are exactly those with the least `Σ f²` for
their total (`sqSumOver_minimal_iff`).

**Credits.** The end state in the first point is the *quantized consensus distribution* of Kashyap,
Başar and Srikant (Automatica 43, 1192, 2007, Section 1.2, equation (1)): every value is `L` or
`L + 1`, with the total kept. In their setting, without a floor, a move across a gap of `2` or more
lowers the sum `V` of squared deviations from the mean by at least `2` (Lemma 5), so there are at
most `(V - Vmin) / 2` such moves (Appendix B). That the most even whole numbers have the least sum
of squares is standard. The floor `c` is a small addition, and the condition `n · c ≤ S` is a
counting argument.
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

theorem profile_of_close (f : ι → Nat) : ∀ L : List ι,
    (∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + 1) →
    (∀ i ∈ L, f i = sumOver L f / L.length ∨ f i = sumOver L f / L.length + 1) ∧
      sumOver L (fun i => f i - sumOver L f / L.length) = sumOver L f % L.length
  | [], _ => ⟨fun _ hi => (nomatch hi), rfl⟩
  | x :: rest, hclose => by
      obtain ⟨i0, hi0, hmin⟩ := exists_min f (x :: rest) (List.cons_ne_nil x rest)
      generalize hM : x :: rest = L at *
      have hn : 0 < L.length := length_pos_of_mem hi0
      have hS : sumOver L f = L.length * f i0 + sumOver L (fun i => f i - f i0) := by
        rw [← sumOver_const, ← sumOver_add]
        exact sumOver_congr L (fun i hi => by
          have := hmin i hi
          omega)
      have hr : sumOver L (fun i => f i - f i0) < L.length := by
        have h := sumOver_lt_length_mul (g := fun i => f i - f i0) (B := 1)
          (fun i hi => by
            have := hclose i hi i0 hi0
            show f i - f i0 ≤ 1
            omega) hi0 (by
            show f i0 - f i0 < 1
            omega)
        rwa [Nat.mul_one] at h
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

/-- **Counts.** If the amounts of the `n` accounts of `L` are pairwise within one unit and `S` is
    their total, then exactly `S % n` accounts hold `S / n + 1`, the other `n - S % n` hold `S / n`,
    and none holds anything else. -/
theorem countVal_of_close (f : ι → Nat) (L : List ι)
    (hclose : ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + 1) (v : Nat) :
    countVal L f v =
      if v = sumOver L f / L.length + 1 then sumOver L f % L.length
      else if v = sumOver L f / L.length then L.length - sumOver L f % L.length
      else 0 := by
  obtain ⟨hv, hr⟩ := profile_of_close f L hclose
  rw [countVal_eq f L _ hv v, hr]

-- Summed bracket inequality: `(2q+1) Σ g ≤ Σ g² + n q(q+1)` for every `g` ...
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

-- ... with equality when every value is `q` or `q + 1`.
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

variable [DecidableEq ι]

/-- **Least sum of squares.** Among all states with the same total on `L`, `f` has the least `Σ f²`
    exactly when its amounts on `L` are pairwise within one unit. -/
theorem sqSumOver_minimal_iff {L : List ι} (hL : L.Nodup) (f : ι → Nat) :
    (∀ g : ι → Nat, sumOver L g = sumOver L f → sqSumOver L f ≤ sqSumOver L g) ↔
      ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + 1 := by
  constructor
  · -- If `i` is two or more ahead of `j`, a move from `i` to `j` lowers the sum of squares.
    intro hmin i hi j hj
    rcases Nat.lt_or_ge (f j + 1) (f i) with hlt | hge
    · exfalso
      have hm := hmin (guardedShift 0 f i j) (sumOver_guardedShift hL 0 f hi hj)
      rcases guardedShift_drop_or_eq hL 0 f hi hj with h | h
      · omega
      · have h0 := (guardedShift_eq_self_iff 0 f i j).1 h
        have := (shiftAmount_eq_zero_iff 0 f i j (Nat.zero_le _)).1 h0
        omega
    · exact hge
  · intro hclose g hg
    have h1 := bracket_sumOver_eq _ f L (profile_of_close f L hclose).1
    have h2 := bracket_sumOver_le (sumOver L f / L.length) g L
    rw [hg] at h2
    omega

/-! ## Settled states of a complete schedule -/

theorem walks_of_complete {L : List ι} {pairs : List (ι × ι)} (hC : Complete L pairs) :
    ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ 1 ∧ Walk pairs i k n := by
  intro i hi k hk
  by_cases hik : i = k
  · rw [hik]
    exact ⟨0, Nat.zero_le _, Walk.refl k⟩
  · exact ⟨1, Nat.le_refl _, Walk.step (hC i hi k hk hik) (Walk.refl k)⟩

-- With `n · c ≤ S`, the amounts in a settled state are pairwise within one unit ...
theorem close_of_complete {L : List ι} {pairs : List (ι × ι)} (hC : Complete L pairs) {c : Nat}
    {f : ι → Nat} (hb : ∀ e ∈ pairs, f e.1 ≤ c ∨ f e.1 ≤ f e.2 + 1)
    (hT : L.length * c ≤ sumOver L f) : ∀ i ∈ L, ∀ j ∈ L, f i ≤ f j + 1 :=
  spread_le_of_walks hb (floor_of_walks (D := 1) hb (walks_of_complete hC) hT)
    (walks_of_complete hC)

-- ... and with `S < n · c` nobody holds more than `c`.
theorem le_floor_of_complete {L : List ι} {pairs : List (ι × ι)} (hC : Complete L pairs) {c : Nat}
    {f : ι → Nat} (hb : ∀ e ∈ pairs, f e.1 ≤ c ∨ f e.1 ≤ f e.2 + 1)
    (hT : sumOver L f < L.length * c) : ∀ i ∈ L, f i ≤ c := by
  rcases forall_mem_or_exists (fun i => c ≤ f i) L with h | ⟨k, hk, hlt⟩
  · have := length_mul_le_sumOver h
    exact absurd hT (by omega)
  · intro i hi
    obtain ⟨n, hn, w⟩ := walks_of_complete hC i hi k hk
    rcases w.spread hb with h | h <;> omega

/-! ## Repeated sweeps of a complete schedule -/

theorem sweep_reaches_close {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (hC : Complete L pairs) (f : ι → Nat)
    (hT : L.length * c ≤ sumOver L f) {k : Nat} (hk : excessPotential L f / 2 ≤ k) :
    ∀ i ∈ L, ∀ j ∈ L, iter (sweep c pairs) k f i ≤ iter (sweep c pairs) k f j + 1 :=
  close_of_complete hC
    ((sweep_eq_self_iff_stuck_or_close c pairs _).1 (sweep_settled_from hL c pairs hS f hk))
    (by rwa [iter_sweep_sumOver hL c pairs hS])

/-- **Outcome on a complete schedule.** Let the total `S` on the `n` accounts of `L` be at least
    `n · c`; the start is otherwise arbitrary, and accounts may begin below the floor. After `E / 2`
    sweeps or more, each account holds `S / n` or `S / n + 1`, and exactly `S % n` of them hold the
    larger amount. (By `sweep_settled_from` the state itself no longer changes.) -/
theorem sweep_reaches_profile {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (hC : Complete L pairs) (f : ι → Nat)
    (hT : L.length * c ≤ sumOver L f) {k : Nat} (hk : excessPotential L f / 2 ≤ k) :
    (∀ i ∈ L, iter (sweep c pairs) k f i = sumOver L f / L.length ∨
        iter (sweep c pairs) k f i = sumOver L f / L.length + 1) ∧
      countVal L (iter (sweep c pairs) k f) (sumOver L f / L.length + 1) =
        sumOver L f % L.length := by
  have hclose := sweep_reaches_close hL c pairs hS hC f hT hk
  have hv := (profile_of_close _ L hclose).1
  have hn := countVal_of_close _ L hclose (sumOver L f / L.length + 1)
  rw [iter_sweep_sumOver hL c pairs hS] at hv hn
  rw [if_pos' rfl] at hn
  exact ⟨hv, hn⟩

/-- **Sharing alone brings everyone to the floor exactly when there is enough.** On a complete
    schedule, from any start, some number of sweeps brings every account of `L` to at least `c` if
    and only if the total is at least `n · c`. (Then `E / 2` sweeps do, and by `sweep_floor`
    everyone stays there.) -/
theorem sweep_reaches_floor_iff {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (hC : Complete L pairs) (f : ι → Nat) :
    (∃ k, ∀ i ∈ L, c ≤ iter (sweep c pairs) k f i) ↔ L.length * c ≤ sumOver L f := by
  constructor
  · rintro ⟨k, hk⟩
    have h := length_mul_le_sumOver hk
    rwa [iter_sweep_sumOver hL c pairs hS] at h
  · intro hT
    exact ⟨excessPotential L f / 2, (sweep_reaches_floor_of_total hL c pairs hS f 1
      (walks_of_complete hC) hT (Nat.le_refl _)).1⟩

/-- **When there is not enough, nobody ends above the floor.** On a complete schedule, if the total
    on the `n` accounts of `L` is less than `n · c`, each of them holds at most `c` after `E / 2`
    sweeps or more. -/
theorem sweep_short_total {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (hC : Complete L pairs) (f : ι → Nat)
    (hT : sumOver L f < L.length * c) {k : Nat} (hk : excessPotential L f / 2 ≤ k) :
    ∀ i ∈ L, iter (sweep c pairs) k f i ≤ c :=
  le_floor_of_complete hC
    ((sweep_eq_self_iff_stuck_or_close c pairs _).1 (sweep_settled_from hL c pairs hS f hk))
    (by rwa [iter_sweep_sumOver hL c pairs hS])

-- Floor 10, accounts (40, 3, 12). The second starts below the floor; the total 55 is at least 30,
-- and one sweep over the six ordered pairs brings everyone to 18 or 19.
example : [0, 1, 2].map (sweep 10 [((0 : Nat), 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
    (fun i => if i = 0 then 40 else if i = 1 then 3 else 12)) = [19, 18, 18] := by decide

/-! ## The same outcome in any order -/

/-- **The same counts in any order.** Let every pair of a complete schedule keep coming back, in any
    order, and let the total `S` on the `n` accounts of `L` be at least `n · c`; the start is
    otherwise arbitrary. From some time on the state does not change, each account holds `S / n` or
    `S / n + 1`, and exactly `S % n` of them hold the larger amount. -/
theorem recurrent_run_reaches_profile {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (hT : L.length * c ≤ sumOver L f)
    (pairs : List (ι × ι)) (hC : Complete L pairs)
    (hrec : ∀ t, ∀ e ∈ pairs, ∃ i, s (t + i) = e) :
    ∃ T, (∀ t, T ≤ t → run c s f t = run c s f T) ∧
      (∀ i ∈ L, run c s f T i = sumOver L f / L.length ∨
        run c s f T i = sumOver L f / L.length + 1) ∧
      countVal L (run c s f T) (sumOver L f / L.length + 1) = sumOver L f % L.length := by
  obtain ⟨T, hset, _⟩ := recurrent_run_settles hL c s hs f pairs hrec
  have hclose := close_of_complete hC hset (by rwa [run_sumOver hL c s hs f T])
  have hv := (profile_of_close _ L hclose).1
  have hn := countVal_of_close _ L hclose (sumOver L f / L.length + 1)
  rw [run_sumOver hL c s hs f T] at hv hn
  rw [if_pos' rfl] at hn
  exact ⟨T, run_stays_of_settled c s f T
    (fun t _ => Or.inr (hclose _ (hs t).1 _ (hs t).2)), hv, hn⟩

end Profile

end CosmicCovenant.Abstract
