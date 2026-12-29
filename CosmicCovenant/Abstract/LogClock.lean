import CosmicCovenant.Abstract.Schedules
import CosmicCovenant.Abstract.Spread

/-!
# A settling bound that is linear in the number of bits

The bound `E / 2` on the number of sweeps, `E` being the starting excess (`sweep_settled_from`),
grows with the square of the amounts. Here is one that grows with the number of their binary
digits. Take `n` accounts, any two of them joined by a walk of at most `D` scheduled steps, and
any start with `Σ f² < 2 ^ b`.

* `m` scheduled pairs, swept again and again, change nothing after `18 · n · D² · m · b` sweeps
  (`sweep_settled_log`). For `n ≤ 2 ^ j` amounts below `2 ^ w`, `b = 2w + j` will do
  (`sweep_settled_bits`). On a complete schedule `D = 1` (`walks_of_complete`).
* In any order in which every pair comes back within `W` steps, the state is settled after at most
  `18 · n · D² · W · b` windows of `W` steps (`windowed_run_settles_log`). Repeated sweeps are the
  case where the pairs come back in a fixed cycle (`iter_sweep_eq_run`).

The constant is crude: for small amounts `E / 2` is the smaller bound. Neither bound uses the
spectral gap of the network.

**Why.** Let one window move `T > 0` units in all. Every pair has its turn in the window, so at its
start the gap of each pair, counted from the floor, is at most `2T + 1 ≤ 3T`. Along walks the
amounts above the floor therefore lie within `3DT` of each other, and the potential defined below
is at most `n · (3DT)²`. By the Cauchy–Schwarz inequality `T² ≤ W · Σ d²` for the amounts `d`
moved, and the potential falls by at least `Σ d²`. So every window that moves something removes at
least one part in `9 · n · D² · W` of the potential.

**Credits.** Bounds of this kind are known. Dinitz, Dolev and Kumar (2020, arXiv:2010.02486v1,
Theorem 2) move half the gap, rounded down, on an undirected graph of diameter `D` in synchronous
rounds, each node offering to its neighbour with the least load; from a starting spread `K` they
reach a settled state in time `O(n D log(n K / D) + n D²)`, again without the spectral gap. Their
Lemma 1 is the drop of the potential by at least `2 d²` when `d` units cross a gap of at least `2d`.
For real amounts, and undirected graphs that connect all nodes in every block of `B` steps, Nedić,
Olshevsky, Ozdaglar and Tsitsiklis (IEEE Trans. Automat. Control 54, 2506, 2009; arXiv:0711.4179,
Theorem 2) bring the variance down to a fraction `ε` in `O(n² B log(1/ε))` steps. The setting here
is different: one pair at a time, pairs used in one direction, any order with a window `W`, and a
floor. We did not find this statement elsewhere. The proof is of the same kind as theirs, and the
count is cruder.
-/

universe u

namespace CosmicCovenant.Abstract

/-! ## A potential that works from any start

Once every account of `L` is at or above the floor the potential is the excess. Before that it is
the sum of the squares of what the accounts hold above the floor. -/

section Potential

variable {ι : Type u}

/-- The excess if every account of `L` is at or above the floor `c`; otherwise the sum of the
    squares of what the accounts hold above `c`. -/
def floorPotential (L : List ι) (c : Nat) (f : ι → Nat) : Nat :=
  if ∀ i ∈ L, c ≤ f i then excessPotential L f else sqSumOver L (fun i => f i - c)

-- The excess is at most the sum of squares counted from any level below all the amounts.
theorem excessPotential_le_sub {L : List ι} {f : ι → Nat} {a : Nat} (h : ∀ i ∈ L, a ≤ f i) :
    excessPotential L f ≤ sqSumOver L (fun i => f i - a) := by
  have hS : sumOver L f = L.length * a + sumOver L (fun i => f i - a) := by
    rw [← sumOver_const, ← sumOver_add]
    exact sumOver_congr L (fun i hi => by
      have := h i hi
      omega)
  have hQ : sqSumOver L f = L.length * (a * a) + 2 * a * sumOver L (fun i => f i - a) +
      sqSumOver L (fun i => f i - a) := by
    unfold sqSumOver
    rw [← sumOver_const, ← sumOver_mul_left, ← sumOver_add, ← sumOver_add]
    exact sumOver_congr L (fun i hi => by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (h i hi)
      have e : f i - a = t := by omega
      show f i * f i = a * a + 2 * a * (f i - a) + (f i - a) * (f i - a)
      rw [e, ht, Nat.mul_assoc 2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm t a]
      omega)
  unfold excessPotential
  rcases Nat.eq_zero_or_pos L.length with h0 | hn
  · rw [hQ, List.eq_nil_of_length_eq_zero h0]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq (by
      show 0 * (a * a) + 2 * a * 0 + 0 = 0
      omega))
  · have hdiv : L.length * (a * a) + 2 * a * sumOver L (fun i => f i - a) ≤
        sumOver L f * sumOver L f / L.length := by
      rw [Nat.le_div_iff_mul_le hn, hS]
      generalize sumOver L (fun i => f i - a) = d
      generalize L.length = n
      have e1 : (n * a + d) * (n * a + d) = n * a * (n * a) + 2 * (n * a * d) + d * d := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d (n * a)]
        omega
      have e2 : (n * (a * a) + 2 * a * d) * n = n * a * (n * a) + 2 * (n * a * d) := by
        rw [Nat.add_mul, Nat.mul_mul_mul_comm n a n a, Nat.mul_right_comm n (a * a) n,
          Nat.mul_assoc 2 a d, Nat.mul_assoc 2 (a * d) n, Nat.mul_comm (a * d) n,
          ← Nat.mul_assoc n a d]
      rw [e1, e2]
      exact Nat.le_add_right _ _
    omega

theorem floorPotential_le_sub (L : List ι) (c : Nat) (f : ι → Nat) :
    floorPotential L c f ≤ sqSumOver L (fun i => f i - c) := by
  unfold floorPotential
  by_cases h : ∀ i ∈ L, c ≤ f i
  · rw [if_pos' h]
    exact excessPotential_le_sub h
  · rw [if_neg' h]
    exact Nat.le_refl _

theorem floorPotential_le_sqSumOver (L : List ι) (c : Nat) (f : ι → Nat) :
    floorPotential L c f ≤ sqSumOver L f :=
  Nat.le_trans (floorPotential_le_sub L c f)
    (sumOver_le L (fun _ _ => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)))

theorem sqSumOver_le_length_mul {L : List ι} {g : ι → Nat} {B : Nat} (h : ∀ i ∈ L, g i ≤ B) :
    sqSumOver L g ≤ L.length * (B * B) := by
  rw [← sumOver_const]
  exact sumOver_le L (fun i hi => Nat.mul_le_mul (h i hi) (h i hi))

end Potential

/-! ## What one window does to it -/

section Window

variable {ι : Type u}

-- One guarded move, counted from the floor: the sum of squares falls by at least `t²`.
theorem sq_surplus_step {x y c t : Nat} (h1 : t ≤ x - c) (h2 : 2 * t ≤ x - y) :
    (x - t - c) * (x - t - c) + (y + t - c) * (y + t - c) + t * t ≤
      (x - c) * (x - c) + (y - c) * (y - c) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero]
    exact Nat.le_refl _
  · -- `p` is what the giver keeps above `c`, `r` what the receiver gains above `c`.
    obtain ⟨p, hp⟩ : ∃ p, x - c = p + t := ⟨x - c - t, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, y + t - c = (y - c) + r := ⟨(y + t - c) - (y - c), by omega⟩
    have e1 : x - t - c = p := by omega
    have hm : r * ((y - c) + ((y - c) + r)) ≤ t * (p + p) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [e1, hr, hp]
    generalize y - c = q at *
    simp only [Nat.add_mul, Nat.mul_add] at hm ⊢
    simp only [Nat.mul_comm r q, Nat.mul_comm t p] at hm ⊢
    omega

variable [DecidableEq ι]

theorem surplus_guardedShift_add_sq {L : List ι} (hL : L.Nodup) (c : Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (fun k => guardedShift c f u v k - c) +
        shiftAmount c f u v * shiftAmount c f u v ≤ sqSumOver L (fun k => f k - c) := by
  by_cases huv : u = v
  · subst huv
    rw [guardedShift_self, shiftAmount_self]
    exact Nat.le_refl _
  · have h := sumOver_update_two hL hu hv huv (f := fun k => (f k - c) * (f k - c))
      (g := fun k => (guardedShift c f u v k - c) * (guardedShift c f u v k - c))
      (fun k hku hkv => by
        show (guardedShift c f u v k - c) * (guardedShift c f u v k - c) = (f k - c) * (f k - c)
        rw [guardedShift_other c f u v hku hkv])
    simp only [guardedShift_source, guardedShift_target c f huv] at h
    have hs := sq_surplus_step (shiftAmount_le_surplus c f u v) (two_shiftAmount_le_gap c f u v)
    show sumOver L (fun k => (guardedShift c f u v k - c) * (guardedShift c f u v k - c)) + _ ≤
      sumOver L (fun k => (f k - c) * (f k - c))
    omega

theorem surplus_run_add_runSqVolume {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) : ∀ t,
    sqSumOver L (fun k => run c s f t k - c) + runSqVolume c s f t ≤ sqSumOver L (fun k => f k - c)
  | 0 => Nat.le_refl _
  | t + 1 => by
      have ih := surplus_run_add_runSqVolume hL c s hs f t
      have hstep : sqSumOver L (fun k => run c s f (t + 1) k - c) +
          stepAmount c s f t * stepAmount c s f t ≤ sqSumOver L (fun k => run c s f t k - c) :=
        surplus_guardedShift_add_sq hL c (run c s f t) (hs t).1 (hs t).2
      show sqSumOver L (fun k => run c s f (t + 1) k - c) +
        (runSqVolume c s f t + stepAmount c s f t * stepAmount c s f t) ≤ _
      omega

theorem guardedShift_change_le (c : Nat) (f : ι → Nat) (u v k : ι) :
    f k ≤ guardedShift c f u v k + shiftAmount c f u v ∧
      guardedShift c f u v k ≤ f k + shiftAmount c f u v := by
  by_cases hku : k = u
  · rw [hku, guardedShift_source]
    exact ⟨by omega, by omega⟩
  · by_cases hkv : k = v
    · rw [hkv, guardedShift_target c f (fun h => hku (hkv.trans h.symm))]
      exact ⟨by omega, by omega⟩
    · rw [guardedShift_other c f u v hku hkv]
      exact ⟨by omega, by omega⟩

theorem run_change_le (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (k : ι) : ∀ t,
    f k ≤ run c s f t k + runVolume c s f t ∧ run c s f t k ≤ f k + runVolume c s f t
  | 0 => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | t + 1 => by
      have ih := run_change_le c s f k t
      have h : run c s f t k ≤ run c s f (t + 1) k + stepAmount c s f t ∧
          run c s f (t + 1) k ≤ run c s f t k + stepAmount c s f t :=
        guardedShift_change_le c (run c s f t) (s t).1 (s t).2 k
      show f k ≤ run c s f (t + 1) k + (runVolume c s f t + stepAmount c s f t) ∧
        run c s f (t + 1) k ≤ f k + (runVolume c s f t + stepAmount c s f t)
      exact ⟨by omega, by omega⟩

theorem runVolume_mono (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (t : Nat) :
    ∀ i, runVolume c s f t ≤ runVolume c s f (t + i)
  | 0 => Nat.le_refl _
  | i + 1 => Nat.le_trans (runVolume_mono c s f t i) (Nat.le_add_right _ _)

-- A pair used within the first `t` steps has a starting gap, counted from the floor, of at most
-- twice the volume of those steps plus one.
theorem pair_gap_le (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) {i t : Nat} (hi : i < t) :
    f (s i).1 - c ≤ (f (s i).2 - c) + (2 * runVolume c s f t + 1) := by
  have h1 := (run_change_le c s f (s i).1 i).1
  have h2 := (run_change_le c s f (s i).2 i).2
  have h3 : runVolume c s f i + stepAmount c s f i ≤ runVolume c s f t := by
    have h := runVolume_mono c s f (i + 1) (t - (i + 1))
    rw [Nat.add_sub_cancel' hi] at h
    exact h
  have h4 : run c s f i (s i).1 - c ≤ (run c s f i (s i).2 - c) + (2 * stepAmount c s f i + 1) := by
    unfold stepAmount shiftAmount
    rw [halfGap_eq]
    omega
  omega

omit [DecidableEq ι] in
theorem walk_gap_le {pairs : List (ι × ι)} {g : ι → Nat} {G : Nat}
    (hg : ∀ e ∈ pairs, g e.1 ≤ g e.2 + G) {i k : ι} {n : Nat} (w : Walk pairs i k n) :
    g i ≤ g k + n * G := by
  induction w with
  | refl _ => exact Nat.le_add_right _ _
  | @step i j k n hij _ ih =>
      have h : g i ≤ g j + G := hg _ hij
      rw [Nat.succ_mul]
      omega

theorem productiveCount_le_time (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : ∀ t,
    productiveCount c s f t ≤ t
  | 0 => Nat.le_refl _
  | t + 1 => by
      have ih := productiveCount_le_time c s f t
      show productiveCount c s f t + (if 0 < stepAmount c s f t then 1 else 0) ≤ t + 1
      split <;> omega

-- What a window moves lowers the potential by at least the sum of the squares moved ...
theorem floorPotential_run_add {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (t : Nat) :
    floorPotential L c (run c s f t) + runSqVolume c s f t ≤ floorPotential L c f := by
  by_cases h : ∀ i ∈ L, c ≤ f i
  · have h' : ∀ i ∈ L, c ≤ run c s f t i := by
      intro i hi
      have h1 := run_floor c s f i t
      have h2 := h i hi
      omega
    have hE := excessPotential_run_add_runSqVolume hL c s hs f t
    unfold floorPotential
    rw [if_pos' h, if_pos' h']
    omega
  · have hG := surplus_run_add_runSqVolume hL c s hs f t
    have hle := floorPotential_le_sub L c (run c s f t)
    have e : floorPotential L c f = sqSumOver L (fun i => f i - c) := if_neg' h
    rw [e]
    omega

-- ... and the potential is at most `9 · n · D² · W` times that sum.
theorem floorPotential_le_runSqVolume {L : List ι} (c : Nat) (s : Nat → ι × ι) (f : ι → Nat)
    {pairs : List (ι × ι)} {W : Nat} (hW : ∀ e ∈ pairs, ∃ i, i < W ∧ s i = e) {D : Nat}
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) (hpos : 0 < runVolume c s f W) :
    floorPotential L c f ≤ 9 * L.length * (D * D) * W * runSqVolume c s f W := by
  have hcs : runVolume c s f W * runVolume c s f W ≤ W * runSqVolume c s f W :=
    Nat.le_trans (runVolume_sq_le c s f W)
      (Nat.mul_le_mul_right _ (productiveCount_le_time c s f W))
  have hpair : ∀ e ∈ pairs, f e.1 - c ≤ (f e.2 - c) + 3 * runVolume c s f W := by
    intro e he
    obtain ⟨i, hi, hsi⟩ := hW e he
    have h := pair_gap_le c s f hi
    rw [hsi] at h
    omega
  have hwalk : ∀ i ∈ L, ∀ k ∈ L, f i - c ≤ (f k - c) + D * (3 * runVolume c s f W) := by
    intro i hi k hk
    obtain ⟨n, hn, w⟩ := hconn i hi k hk
    have h1 := walk_gap_le (g := fun x => f x - c) hpair w
    have h2 := Nat.mul_le_mul_right (3 * runVolume c s f W) hn
    exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)
  have hB : floorPotential L c f ≤
      L.length * (D * (3 * runVolume c s f W) * (D * (3 * runVolume c s f W))) := by
    rcases forall_mem_or_exists (fun i => c ≤ f i) L with h | ⟨k, hk, hlt⟩
    · rcases Nat.eq_zero_or_pos (floorPotential L c f) with h0 | hp
      · rw [h0]
        exact Nat.zero_le _
      · have hne : L ≠ [] := by
          intro hL
          subst hL
          have h0 : floorPotential [] c f ≤ 0 := floorPotential_le_sub [] c f
          omega
        obtain ⟨k, hk, hmin⟩ := exists_min f L hne
        have e : floorPotential L c f = excessPotential L f := if_pos' h
        rw [e]
        refine Nat.le_trans (excessPotential_le_sub hmin) (sqSumOver_le_length_mul ?_)
        intro i hi
        have h1 := hwalk i hi k hk
        have h2 := h k hk
        show f i - f k ≤ _
        omega
    · refine Nat.le_trans (floorPotential_le_sub L c f) (sqSumOver_le_length_mul ?_)
      intro i hi
      have h1 := hwalk i hi k hk
      show f i - c ≤ _
      omega
  have e : L.length * (D * (3 * runVolume c s f W) * (D * (3 * runVolume c s f W))) =
      9 * L.length * (D * D) * (runVolume c s f W * runVolume c s f W) := by
    have a : D * (3 * runVolume c s f W) * (D * (3 * runVolume c s f W)) =
        9 * ((D * D) * (runVolume c s f W * runVolume c s f W)) := by
      rw [Nat.mul_mul_mul_comm D _ D _, Nat.mul_mul_mul_comm 3 _ 3 _, Nat.mul_left_comm]
    rw [a, Nat.mul_left_comm L.length 9, Nat.mul_assoc 9 L.length, Nat.mul_assoc 9,
      Nat.mul_assoc L.length]
  rw [e] at hB
  refine Nat.le_trans hB ?_
  rw [Nat.mul_assoc (9 * L.length * (D * D))]
  exact Nat.mul_le_mul_left _ hcs

end Window

/-! ## The bound for windows, in any order -/

section Settling

-- If at every time either `P` holds or a positive `φ` loses at least one part in `K`, then `P`
-- holds at some time at most `2 · K · b`, where `φ` starts below `2 ^ b`.
theorem exists_idle (K : Nat) (φ : Nat → Nat) (P : Nat → Prop)
    (h : ∀ j, P j ∨ (0 < φ j ∧ K * φ (j + 1) + φ j ≤ K * φ j)) :
    ∀ b j0, φ j0 < 2 ^ b → ∃ j, j ≤ j0 + 2 * K * b ∧ P j
  | 0, j0, hj => by
      rcases h j0 with hP | ⟨hpos, _⟩
      · exact ⟨j0, Nat.le_add_right _ _, hP⟩
      · rw [Nat.pow_zero] at hj
        exact absurd hj (by omega)
  | b + 1, j0, hj => by
      have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := by rw [Nat.pow_succ]
      -- After `i` steps: done, or below `2 ^ b`, or `K · φ` has lost `i · 2 ^ b`.
      have walk : ∀ i, (∃ j, j ≤ j0 + i ∧ (P j ∨ φ j < 2 ^ b)) ∨
          K * φ (j0 + i) + i * 2 ^ b ≤ K * φ j0 := by
        intro i
        induction i with
        | zero =>
            refine Or.inr ?_
            rw [Nat.zero_mul]
            exact Nat.le_refl _
        | succ i ih =>
            rcases ih with ⟨j, hle, hor⟩ | hsum
            · exact Or.inl ⟨j, Nat.le_succ_of_le hle, hor⟩
            · rcases h (j0 + i) with hP | ⟨_, hd⟩
              · exact Or.inl ⟨j0 + i, Nat.le_succ _, Or.inl hP⟩
              · rcases Nat.lt_or_ge (φ (j0 + i)) (2 ^ b) with hlt | hge
                · exact Or.inl ⟨j0 + i, Nat.le_succ _, Or.inr hlt⟩
                · refine Or.inr ?_
                  rw [Nat.succ_mul]
                  show K * φ (j0 + i + 1) + (i * 2 ^ b + 2 ^ b) ≤ _
                  omega
      rcases walk (2 * K) with ⟨j, hle, hP | hlt⟩ | hsum
      · refine ⟨j, Nat.le_trans hle (Nat.add_le_add_left ?_ _), hP⟩
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
      · obtain ⟨j', hle', hP⟩ := exists_idle K φ P h b j hlt
        refine ⟨j', ?_, hP⟩
        have e : 2 * K * (b + 1) = 2 * K * b + 2 * K := Nat.mul_succ _ _
        omega
      · rcases h j0 with hP | ⟨hpos, hd⟩
        · exact ⟨j0, Nat.le_add_right _ _, hP⟩
        · exfalso
          rcases Nat.eq_zero_or_pos K with hK | hK
          · rw [hK, Nat.zero_mul, Nat.zero_mul] at hd
            omega
          · have h1 := Nat.mul_lt_mul_of_pos_left hj hK
            have h2 : K * 2 ^ (b + 1) = 2 * K * 2 ^ b := by
              rw [hpow, Nat.mul_comm (2 ^ b) 2, ← Nat.mul_assoc, Nat.mul_comm K 2]
            omega

variable {ι : Type u} [DecidableEq ι]

theorem run_add (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) (a : Nat) : ∀ t,
    run c s f (a + t) = run c (fun i => s (a + i)) (run c s f a) t
  | 0 => rfl
  | t + 1 => by
      show guardedShift c (run c s f (a + t)) (s (a + t)).1 (s (a + t)).2 =
        guardedShift c (run c (fun i => s (a + i)) (run c s f a) t) (s (a + t)).1 (s (a + t)).2
      rw [run_add c s f a t]

theorem run_eq_of_volume_eq_zero (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) : ∀ t,
    runVolume c s f t = 0 → run c s f t = f
  | 0, _ => rfl
  | t + 1, h => by
      have h' : runVolume c s f t + stepAmount c s f t = 0 := h
      rw [run_succ_of_unproductive c s f t (by omega)]
      exact run_eq_of_volume_eq_zero c s f t (by omega)

theorem settled_of_volume_eq_zero (c : Nat) (s : Nat → ι × ι) (f : ι → Nat)
    {pairs : List (ι × ι)} {W : Nat} (hW : ∀ e ∈ pairs, ∃ i, i < W ∧ s i = e)
    (h : runVolume c s f W = 0) : ∀ e ∈ pairs, f e.1 ≤ c ∨ f e.1 ≤ f e.2 + 1 := by
  intro e he
  obtain ⟨i, hi, hsi⟩ := hW e he
  have h1 := runVolume_mono c s f (i + 1) (W - (i + 1))
  rw [Nat.add_sub_cancel' hi, h] at h1
  have h2 : runVolume c s f i + stepAmount c s f i ≤ 0 := h1
  have h3 : stepAmount c s f i = 0 := by omega
  unfold stepAmount at h3
  rw [run_eq_of_volume_eq_zero c s f i (by omega), hsi] at h3
  exact (shiftAmount_eq_zero_iff_stuck_or_close c f e.1 e.2).1 h3

/-- **Settling in any order, linear in the number of bits.** Let any two of the `n` accounts of `L`
    be joined by a walk of at most `D` steps along `pairs`, let every pair of `pairs` occur in every
    `W` consecutive steps, and start anywhere with `Σ f² < 2 ^ b`. At some time
    `T ≤ (18 · n · D² · W · b) · W` every pair `(u, v)` of `pairs` is settled: `u` holds at most `c`,
    or at most one unit more than `v`. If no other pair is ever used, the state does not change
    after `T`. -/
theorem windowed_run_settles_log {L : List ι} (hL : L.Nodup) (c : Nat) (s : Nat → ι × ι)
    (hs : RunSupported L s) (f : ι → Nat) (pairs : List (ι × ι)) (W : Nat)
    (hW : ∀ t, ∀ e ∈ pairs, ∃ i, i < W ∧ s (t + i) = e) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) (b : Nat)
    (hb : sqSumOver L f < 2 ^ b) :
    ∃ T, T ≤ 18 * L.length * (D * D) * W * b * W ∧
      (∀ e ∈ pairs, run c s f T e.1 ≤ c ∨ run c s f T e.1 ≤ run c s f T e.2 + 1) ∧
      ((∀ t, s t ∈ pairs) → ∀ t, T ≤ t → run c s f t = run c s f T) := by
  obtain ⟨j, hj, hidle⟩ := exists_idle (9 * L.length * (D * D) * W)
    (fun j => floorPotential L c (run c s f (j * W)))
    (fun j => runVolume c (fun i => s (j * W + i)) (run c s f (j * W)) W = 0)
    (fun j => by
      rcases Nat.eq_zero_or_pos (runVolume c (fun i => s (j * W + i)) (run c s f (j * W)) W)
        with h0 | hpos
      · exact Or.inl h0
      · refine Or.inr ?_
        have hdrop := floorPotential_run_add hL c (fun i => s (j * W + i))
          (fun i => hs (j * W + i)) (run c s f (j * W)) W
        have hbig := floorPotential_le_runSqVolume (L := L) c (fun i => s (j * W + i))
          (run c s f (j * W)) (hW (j * W)) hconn hpos
        rw [← run_add, ← Nat.succ_mul] at hdrop
        have hsq : 0 < runSqVolume c (fun i => s (j * W + i)) (run c s f (j * W)) W := by
          have hcs := runVolume_sq_le c (fun i => s (j * W + i)) (run c s f (j * W)) W
          rcases Nat.eq_zero_or_pos
            (runSqVolume c (fun i => s (j * W + i)) (run c s f (j * W)) W) with h0 | hp
          · rw [h0, Nat.mul_zero] at hcs
            exact absurd (Nat.mul_pos hpos hpos) (by omega)
          · exact hp
        have hmul := Nat.mul_le_mul_left (9 * L.length * (D * D) * W) hdrop
        rw [Nat.mul_add] at hmul
        show 0 < floorPotential L c (run c s f (j * W)) ∧
          9 * L.length * (D * D) * W * floorPotential L c (run c s f ((j + 1) * W)) +
            floorPotential L c (run c s f (j * W)) ≤
          9 * L.length * (D * D) * W * floorPotential L c (run c s f (j * W))
        have hdrop' : floorPotential L c (run c s f ((j + 1) * W)) +
          runSqVolume c (fun i => s (j * W + i)) (run c s f (j * W)) W ≤
            floorPotential L c (run c s f (j * W)) := hdrop
        have hmul' : 9 * L.length * (D * D) * W * floorPotential L c (run c s f ((j + 1) * W)) +
            9 * L.length * (D * D) * W *
              runSqVolume c (fun i => s (j * W + i)) (run c s f (j * W)) W ≤
            9 * L.length * (D * D) * W * floorPotential L c (run c s f (j * W)) := hmul
        exact ⟨by omega, by omega⟩)
    b 0 (by
      show floorPotential L c (run c s f (0 * W)) < 2 ^ b
      rw [Nat.zero_mul]
      exact Nat.lt_of_le_of_lt (floorPotential_le_sqSumOver L c f) hb)
  have e : 2 * (9 * L.length * (D * D) * W) * b = 18 * L.length * (D * D) * W * b := by
    rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
  rw [Nat.zero_add, e] at hj
  have hset := settled_of_volume_eq_zero c (fun i => s (j * W + i)) (run c s f (j * W))
    (hW (j * W)) hidle
  exact ⟨j * W, Nat.mul_le_mul_right W hj, hset,
    fun hsp => run_stays_of_settled c s f _ (fun t _ => hset _ (hsp t))⟩

end Settling

/-! ## Repeated sweeps are a run in a fixed cycle -/

section Cycle

/-- The entry at position `i` of a list, or `a` beyond its end. -/
def entry {α : Type u} (a : α) : List α → Nat → α
  | [], _ => a
  | x :: _, 0 => x
  | _ :: l, i + 1 => entry a l i

theorem entry_mem {α : Type u} (a : α) : ∀ (l : List α) (i : Nat), i < l.length → entry a l i ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => List.mem_cons.mpr (Or.inl rfl)
  | _ :: l, i + 1, h => List.mem_cons.mpr (Or.inr (entry_mem a l i (Nat.lt_of_succ_lt_succ h)))

theorem exists_entry {α : Type u} (a : α) {x : α} : ∀ {l : List α}, x ∈ l →
    ∃ i, i < l.length ∧ entry a l i = x
  | [], h => nomatch h
  | y :: l, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · obtain ⟨i, hi, he⟩ := exists_entry a h'
        exact ⟨i + 1, Nat.succ_lt_succ hi, he⟩

variable {ι : Type u} [DecidableEq ι]

theorem run_eq_sweep (c : Nat) (a : ι × ι) : ∀ (pairs : List (ι × ι)) (s : Nat → ι × ι)
    (f : ι → Nat), (∀ i, i < pairs.length → s i = entry a pairs i) →
      run c s f pairs.length = sweep c pairs f
  | [], _, _, _ => rfl
  | (u, v) :: rest, s, f, h => by
      have h0 : s 0 = (u, v) := h 0 (Nat.succ_pos _)
      have h1 : run c s f 1 = guardedShift c f u v := by
        show guardedShift c f (s 0).1 (s 0).2 = _
        rw [h0]
      rw [List.length_cons, Nat.add_comm, run_add, h1]
      exact run_eq_sweep c a rest _ _ (fun i hi => by
        show s (1 + i) = entry a rest i
        rw [Nat.add_comm]
        exact h (i + 1) (Nat.succ_lt_succ hi))

/-- Repeated sweeps over `m` pairs are the run that goes through the pairs in a fixed cycle: `k`
    sweeps are its first `k · m` steps. (`a` is a filler for the entry of an empty list.) -/
theorem iter_sweep_eq_run (c : Nat) (a : ι × ι) (pairs : List (ι × ι)) (f : ι → Nat) : ∀ k,
    iter (sweep c pairs) k f =
      run c (fun t => entry a pairs (t % pairs.length)) f (k * pairs.length)
  | 0 => by
      rw [Nat.zero_mul]
      rfl
  | k + 1 => by
      rw [iter_succ', iter_sweep_eq_run c a pairs f k, Nat.succ_mul, run_add]
      exact (run_eq_sweep c a pairs _ _ (fun i hi => by
        show entry a pairs ((k * pairs.length + i) % pairs.length) = entry a pairs i
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi])).symm

omit [DecidableEq ι] in
theorem cycle_window (a : ι × ι) {pairs : List (ι × ι)} (hp : 0 < pairs.length) (t : Nat)
    {e : ι × ι} (he : e ∈ pairs) :
    ∃ i, i < pairs.length ∧ entry a pairs ((t + i) % pairs.length) = e := by
  obtain ⟨j, hj, hje⟩ := exists_entry a he
  have hr := Nat.mod_lt t hp
  have hdm := Nat.div_add_mod t pairs.length
  rcases Nat.lt_or_ge j (t % pairs.length) with hlt | hge
  · refine ⟨j + pairs.length - t % pairs.length, by omega, ?_⟩
    have e1 : t + (j + pairs.length - t % pairs.length) =
        pairs.length * (t / pairs.length + 1) + j := by
      rw [Nat.mul_succ]
      omega
    rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    exact hje
  · refine ⟨j - t % pairs.length, by omega, ?_⟩
    have e1 : t + (j - t % pairs.length) = pairs.length * (t / pairs.length) + j := by omega
    rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    exact hje

/-- **Sweeps settle within a number of sweeps linear in the number of bits.** Let any two of the `n`
    accounts of `L` be joined by a walk of at most `D` scheduled steps, let `m` pairs be scheduled,
    and start anywhere with `Σ f² < 2 ^ b`. Every sweep after the first `18 · n · D² · m · b`
    changes nothing. -/
theorem sweep_settled_log {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) (b : Nat)
    (hb : sqSumOver L f < 2 ^ b) {k : Nat}
    (hk : 18 * L.length * (D * D) * pairs.length * b ≤ k) :
    sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f := by
  match pairs, hS, hconn, hk with
  | [], _, _, _ => rfl
  | a :: rest, hS, hconn, hk =>
      generalize hp : a :: rest = pairs at *
      have hpos : 0 < pairs.length := by
        rw [← hp]
        exact Nat.succ_pos _
      have hsp : ∀ t, entry a pairs (t % pairs.length) ∈ pairs :=
        fun t => entry_mem a pairs _ (Nat.mod_lt t hpos)
      obtain ⟨T, hT, _, hstay⟩ := windowed_run_settles_log hL c
        (fun t => entry a pairs (t % pairs.length)) (fun t => hS _ (hsp t)) f pairs pairs.length
        (fun t e he => cycle_window a hpos t he) D hconn b hb
      have h1 := Nat.mul_le_mul_right pairs.length hk
      have h2 := Nat.mul_le_mul_right pairs.length (Nat.le_succ k)
      rw [← iter_succ' (sweep c pairs) k f, iter_sweep_eq_run c a pairs f (k + 1),
        iter_sweep_eq_run c a pairs f k,
        hstay hsp _ (Nat.le_trans hT (Nat.le_trans h1 h2)), hstay hsp _ (Nat.le_trans hT h1)]

omit [DecidableEq ι] in
theorem sqSumOver_lt_two_pow {L : List ι} {f : ι → Nat} {w j : Nat} (hf : ∀ i ∈ L, f i < 2 ^ w)
    (hn : L.length ≤ 2 ^ j) : sqSumOver L f < 2 ^ (2 * w + j) := by
  have hw : 0 < 2 ^ w := Nat.two_pow_pos w
  have hB : sqSumOver L f ≤ L.length * ((2 ^ w - 1) * (2 ^ w - 1)) :=
    sqSumOver_le_length_mul (fun i hi => Nat.le_sub_one_of_lt (hf i hi))
  have h1 : L.length * ((2 ^ w - 1) * (2 ^ w - 1)) ≤ 2 ^ j * ((2 ^ w - 1) * (2 ^ w - 1)) :=
    Nat.mul_le_mul_right _ hn
  have h2 : (2 ^ w - 1) * (2 ^ w - 1) < 2 ^ w * 2 ^ w :=
    Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) hw
  have h3 := Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos j)
  have e : 2 ^ (2 * w + j) = 2 ^ j * (2 ^ w * 2 ^ w) := by
    rw [Nat.pow_add, Nat.two_mul, Nat.pow_add, Nat.mul_comm]
  omega

/-- **The same in terms of the amounts.** Let any two of the `n ≤ 2 ^ j` accounts of `L` be joined
    by a walk of at most `D` scheduled steps, let `m` pairs be scheduled, and let every amount start
    below `2 ^ w`. Every sweep after the first `18 · n · D² · m · (2w + j)` changes nothing. -/
theorem sweep_settled_bits {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (f : ι → Nat) (D : Nat)
    (hconn : ∀ i ∈ L, ∀ k ∈ L, ∃ n, n ≤ D ∧ Walk pairs i k n) (w j : Nat)
    (hf : ∀ i ∈ L, f i < 2 ^ w) (hn : L.length ≤ 2 ^ j) {k : Nat}
    (hk : 18 * L.length * (D * D) * pairs.length * (2 * w + j) ≤ k) :
    sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f :=
  sweep_settled_log hL c pairs hS f D hconn _ (sqSumOver_lt_two_pow hf hn) hk

end Cycle

-- Three accounts, all six ordered pairs scheduled, one account holding `2 ^ 64 - 1` and the others
-- nothing: `E / 2` allows more than `10 ^ 38` sweeps, the bound above (`D = 1`, `w = 64`, `j = 2`)
-- 42,120.
example : 10 ^ 38 < excessPotential [0, 1, 2] (fun i => if i = 0 then 2 ^ 64 - 1 else 0) / 2 ∧
    18 * 3 * (1 * 1) * 6 * (2 * 64 + 2) = 42120 := by decide

end CosmicCovenant.Abstract
