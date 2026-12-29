import CosmicCovenant.Abstract.Sweep
import CosmicCovenant.Representations.Machine
import CosmicCovenant.Representations.Examples
import CosmicCovenant.Protocol.Game

/-!
# Design formulas (Part IV)

Quantitative rules a system designer can use, derived from Parts I–III.

* **Dissipation law** — one transfer of `t` from `x` to `y` lowers `x² + y²` by exactly
  `2t(x − y − t)` if `t ≤ x − y` (`sq_transfer`); summed over sweeps and epochs this is an exact
  energy balance: `E(after) + D = E(before)`.
* **Lifetime traffic bound** — over any number of epochs, `Σ t² ≤ E₀ / 2` and
  `Σ t ≤ E₀ / 2`: the total volume ever moved is bounded by the initial excess. For one move of
  half the gap `g`, the energy lost is `2 t²`, plus `2 t` if `g` is odd (`halving_dissipation`).
  The bound has further slack when a floor cuts moves short, or when energy is left at the end.
* **Minimal sanction** — `P = S ∸ r·B` is the least penalty at which one grim-trigger deviation
  with `r` rounds left pays no more than caring; when `r·B ≤ S` the two then pay the same. To make
  the deviation pay less takes `P ≥ (S + 1) ∸ r·B`, for `B > 0` (`strict_sanction_iff`). Only this
  one deviation is compared.
* **Register sizing** — `n ≤ 2ᵏ` values below `2ʷ` total less than `2^(w + k)`.
* **Single-change detection** — the wrap-around sum changes whenever exactly one register changes.
  It cannot see units moved from one account to another.
-/

namespace CosmicCovenant.Design

open CosmicCovenant CosmicCovenant.Abstract

universe u

/-! ## Dissipation -/

/-- A transfer `t` of at most half the gap dissipates at least `2t²`. -/
theorem two_sq_le_dissipation (x y t : Nat) (h : 2 * t ≤ x - y) :
    2 * t * t ≤ 2 * t * (x - y - t) :=
  Nat.mul_le_mul_left (2 * t) (by omega)

/-- **Parity correction**: a half-gap move `t = ⌊g/2⌋` across a gap `g` dissipates exactly
    `2t² + 2t·(g mod 2)`. -/
theorem halving_dissipation (g : Nat) :
    2 * (g / 2) * (g - g / 2) = 2 * (g / 2) * (g / 2) + 2 * (g / 2) * (g % 2) := by
  rw [← Nat.mul_add]
  exact congrArg (2 * (g / 2) * ·) (by omega)

variable {ι : Type u} [DecidableEq ι]

/-- Energy dissipated by the bounded move from `u` to `v`: `2t(f u − f v − t)`. -/
def dissipation (c : Nat) (f : ι → Nat) (u v : ι) : Nat :=
  2 * shiftAmount c f u v * (f u - f v - shiftAmount c f u v)

/-- **Exact energy accounting for one move**: `Q(after) + dissipation = Q(before)`. -/
theorem sqSumOver_guardedShift_add_dissipation {L : List ι} (hL : L.Nodup) (c : Nat)
    (f : ι → Nat) {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sqSumOver L (guardedShift c f u v) + dissipation c f u v = sqSumOver L f := by
  by_cases huv : u = v
  · subst huv
    unfold dissipation
    rw [guardedShift_self, shiftAmount_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  · have hupd : sumOver L (fun i => guardedShift c f u v i * guardedShift c f u v i) +
        (f u * f u + f v * f v) = sumOver L (fun i => f i * f i) +
        (guardedShift c f u v u * guardedShift c f u v u +
          guardedShift c f u v v * guardedShift c f u v v) :=
      sumOver_update_two hL hu hv huv (fun k hku hkv => by
        show guardedShift c f u v k * guardedShift c f u v k = f k * f k
        rw [guardedShift_other c f u v hku hkv])
    rw [guardedShift_source, guardedShift_target c f huv] at hupd
    have hd := sq_transfer (f u) (f v) (shiftAmount c f u v)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (two_shiftAmount_le_gap c f u v))
    show sumOver L (fun i => guardedShift c f u v i * guardedShift c f u v i) +
      2 * shiftAmount c f u v * (f u - f v - shiftAmount c f u v) = sumOver L (fun i => f i * f i)
    omega

/-- Dissipation accumulated along one sweep. -/
def sweepDissipation (c : Nat) : List (ι × ι) → (ι → Nat) → Nat
  | [], _ => 0
  | (u, v) :: rest, f => dissipation c f u v + sweepDissipation c rest (guardedShift c f u v)

/-- Squared volume `Σ t²` moved along one sweep. -/
def sweepTraffic (c : Nat) : List (ι × ι) → (ι → Nat) → Nat
  | [], _ => 0
  | (u, v) :: rest, f =>
      shiftAmount c f u v * shiftAmount c f u v + sweepTraffic c rest (guardedShift c f u v)

/-- Volume `Σ t` moved along one sweep. -/
def sweepVolume (c : Nat) : List (ι × ι) → (ι → Nat) → Nat
  | [], _ => 0
  | (u, v) :: rest, f => shiftAmount c f u v + sweepVolume c rest (guardedShift c f u v)

/-- **Exact energy balance of a sweep**: `Q(sweep f) + D = Q(f)`. -/
theorem sqSumOver_sweep_add_dissipation {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (pairs : List (ι × ι)) (f : ι → Nat), Supported L pairs →
      sqSumOver L (sweep c pairs f) + sweepDissipation c pairs f = sqSumOver L f
  | [], f, _ => Nat.add_zero (sqSumOver L f)
  | (u, v) :: rest, f, hS => by
      have hs := supported_cons hS
      have ih := sqSumOver_sweep_add_dissipation hL c rest (guardedShift c f u v) hs.2
      have step := sqSumOver_guardedShift_add_dissipation hL c f hs.1.1 hs.1.2
      show sqSumOver L (sweep c rest (guardedShift c f u v)) +
        (dissipation c f u v + sweepDissipation c rest (guardedShift c f u v)) = sqSumOver L f
      omega

/-- **Exact excess balance of a sweep**: `E(sweep f) + D = E(f)`. -/
theorem excess_sweep_add_dissipation {L : List ι} (hL : L.Nodup) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (f : ι → Nat) :
    excessPotential L (sweep c pairs f) + sweepDissipation c pairs f = excessPotential L f := by
  have hq := sqSumOver_sweep_add_dissipation hL c pairs f hS
  have hk := sq_sumOver_div_le (sweep c pairs f) L
  unfold excessPotential
  rw [sweep_sumOver hL c pairs hS f] at hk ⊢
  omega

/-- Each sweep's squared volume is at most half its dissipation. -/
theorem two_sweepTraffic_le (c : Nat) : ∀ (pairs : List (ι × ι)) (f : ι → Nat),
    2 * sweepTraffic c pairs f ≤ sweepDissipation c pairs f
  | [], _ => Nat.le_refl 0
  | (u, v) :: rest, f => by
      have ih := two_sweepTraffic_le c rest (guardedShift c f u v)
      have h := two_sq_le_dissipation (f u) (f v) (shiftAmount c f u v)
        (two_shiftAmount_le_gap c f u v)
      show 2 * (shiftAmount c f u v * shiftAmount c f u v +
        sweepTraffic c rest (guardedShift c f u v)) ≤
          dissipation c f u v + sweepDissipation c rest (guardedShift c f u v)
      unfold dissipation
      rw [Nat.mul_add, ← Nat.mul_assoc]
      omega

/-- Volume is at most squared volume (every transfer is a whole number of units). -/
theorem sweepVolume_le_sweepTraffic (c : Nat) : ∀ (pairs : List (ι × ι)) (f : ι → Nat),
    sweepVolume c pairs f ≤ sweepTraffic c pairs f
  | [], _ => Nat.le_refl 0
  | (u, v) :: rest, f => by
      have ih := sweepVolume_le_sweepTraffic c rest (guardedShift c f u v)
      have h : shiftAmount c f u v ≤ shiftAmount c f u v * shiftAmount c f u v := by
        rcases Nat.eq_zero_or_pos (shiftAmount c f u v) with h0 | hp
        · rw [h0]; exact Nat.le_refl 0
        · exact Nat.le_mul_of_pos_right _ hp
      show shiftAmount c f u v + sweepVolume c rest (guardedShift c f u v) ≤
        shiftAmount c f u v * shiftAmount c f u v + sweepTraffic c rest (guardedShift c f u v)
      omega

/-! ## Lifetime bounds over epochs -/

/-- Dissipation accumulated over `k` epochs (sweeps). -/
def epochDissipation (c : Nat) (pairs : List (ι × ι)) : Nat → (ι → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sweepDissipation c pairs f + epochDissipation c pairs k (sweep c pairs f)

/-- Squared volume accumulated over `k` epochs. -/
def epochTraffic (c : Nat) (pairs : List (ι × ι)) : Nat → (ι → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sweepTraffic c pairs f + epochTraffic c pairs k (sweep c pairs f)

/-- Volume accumulated over `k` epochs. -/
def epochVolume (c : Nat) (pairs : List (ι × ι)) : Nat → (ι → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sweepVolume c pairs f + epochVolume c pairs k (sweep c pairs f)

/-- **Lifetime energy balance**: `E(after k epochs) + D_k = E₀`, exactly. -/
theorem excess_iter_add_epochDissipation {L : List ι} (hL : L.Nodup) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) : ∀ (k : Nat) (f : ι → Nat),
      excessPotential L (iter (sweep c pairs) k f) + epochDissipation c pairs k f =
        excessPotential L f
  | 0, f => Nat.add_zero _
  | k + 1, f => by
      have ih := excess_iter_add_epochDissipation hL c pairs hS k (sweep c pairs f)
      have step := excess_sweep_add_dissipation hL c pairs hS f
      show excessPotential L (iter (sweep c pairs) k (sweep c pairs f)) +
        (sweepDissipation c pairs f + epochDissipation c pairs k (sweep c pairs f)) =
          excessPotential L f
      omega

theorem two_epochTraffic_le_epochDissipation (c : Nat) (pairs : List (ι × ι)) :
    ∀ (k : Nat) (f : ι → Nat), 2 * epochTraffic c pairs k f ≤ epochDissipation c pairs k f
  | 0, _ => Nat.le_refl 0
  | k + 1, f => by
      have ih := two_epochTraffic_le_epochDissipation c pairs k (sweep c pairs f)
      have h := two_sweepTraffic_le c pairs f
      show 2 * (sweepTraffic c pairs f + epochTraffic c pairs k (sweep c pairs f)) ≤
        sweepDissipation c pairs f + epochDissipation c pairs k (sweep c pairs f)
      omega

theorem epochVolume_le_epochTraffic (c : Nat) (pairs : List (ι × ι)) :
    ∀ (k : Nat) (f : ι → Nat), epochVolume c pairs k f ≤ epochTraffic c pairs k f
  | 0, _ => Nat.le_refl 0
  | k + 1, f => by
      have ih := epochVolume_le_epochTraffic c pairs k (sweep c pairs f)
      have h := sweepVolume_le_sweepTraffic c pairs f
      show sweepVolume c pairs f + epochVolume c pairs k (sweep c pairs f) ≤
        sweepTraffic c pairs f + epochTraffic c pairs k (sweep c pairs f)
      omega

/-- **Lifetime traffic bound**: however many epochs run, the moved volume satisfies
    `2 Σ t ≤ 2 Σ t² ≤ E₀`. -/
theorem lifetime_traffic_le {L : List ι} (hL : L.Nodup) (c : Nat) (pairs : List (ι × ι))
    (hS : Supported L pairs) (k : Nat) (f : ι → Nat) :
    2 * epochVolume c pairs k f ≤ 2 * epochTraffic c pairs k f ∧
      2 * epochTraffic c pairs k f ≤ excessPotential L f := by
  have h1 := epochVolume_le_epochTraffic c pairs k f
  have h2 := two_epochTraffic_le_epochDissipation c pairs k f
  have h3 := excess_iter_add_epochDissipation hL c pairs hS k f
  exact ⟨Nat.mul_le_mul_left 2 h1, by omega⟩

/-! ## Minimal sanction -/

/-- **Minimal sanction**: with penalty `P = S ∸ r·B`, defecting with `r` rounds left pays no more
    than caring. -/
theorem minimal_sanction_deters (t r B S : Nat) :
    iteratedPayoff (grimDeviation t r) B S (S - r * B) ≤
      iteratedPayoff (List.replicate (t + 1 + r) (Strategy.Care, Strategy.Care)) B S (S - r * B) :=
  grim_deviation_unprofitable (by omega)

/-- **No smaller penalty does**: below `S ∸ r·B`, defecting with `r` rounds left pays more than
    caring. -/
theorem below_minimal_sanction_pays {t r B S P : Nat} (hP : P < S - r * B) :
    iteratedPayoff (List.replicate (t + 1 + r) (Strategy.Care, Strategy.Care)) B S P <
      iteratedPayoff (grimDeviation t r) B S P :=
  grim_deviation_profitable (by omega)

/-- **To deter strictly**: for `B > 0`, defecting with `r` rounds left pays less than caring exactly
    when the penalty is at least `(S + 1) ∸ r·B`. -/
theorem strict_sanction_iff {t r B S P : Nat} (hB : 0 < B) :
    iteratedPayoff (grimDeviation t r) B S P <
      iteratedPayoff (List.replicate (t + 1 + r) (Strategy.Care, Strategy.Care)) B S P ↔
        (S + 1) - r * B ≤ P := by
  rw [grimDeviation_payoff, alwaysCare_payoff, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  constructor
  · intro h; omega
  · intro h; omega

/-! ## Register sizing -/

/-- **Register sizing**: `n ≤ 2ᵏ` values, each below `2ʷ`, total below `2^(w + k)`; so a
    `(w + k)`-bit accumulator holds the exact total. -/
theorem sumOver_lt_two_pow {κ : Type u} {L : List κ} {f : κ → Nat} {w k : Nat}
    (hf : ∀ i ∈ L, f i < 2 ^ w) (hn : L.length ≤ 2 ^ k) : sumOver L f < 2 ^ (w + k) := by
  have h1 : sumOver L f ≤ sumOver L (fun _ => 2 ^ w - 1) :=
    sumOver_le L (fun i hi => Nat.le_sub_one_of_lt (hf i hi))
  rw [sumOver_const] at h1
  have h2 : L.length * (2 ^ w - 1) ≤ 2 ^ k * (2 ^ w - 1) := Nat.mul_le_mul_right _ hn
  have h3 : 2 ^ k * (2 ^ w - 1) = 2 ^ k * 2 ^ w - 2 ^ k := Nat.mul_sub_one _ _
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hw : 2 ^ k ≤ 2 ^ k * 2 ^ w := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)
  rw [Nat.pow_add, Nat.mul_comm (2 ^ w) (2 ^ k)]
  omega

/-- Register values of `n ≤ 2ᵏ` agents total below `2^(w + k)`. -/
theorem register_total_lt {w k : Nat} {κ : Type u} {L : List κ} (F : κ → BitVec w)
    (hn : L.length ≤ 2 ^ k) : sumOver L (fun i => (F i).toNat) < 2 ^ (w + k) :=
  sumOver_lt_two_pow (fun i _ => (F i).isLt) hn

/-! ## Single-change detection -/

/-- **Single-change detection**: if exactly one register changes, the wrap-around checksum
    changes. (A pair of opposite changes — a conserving transfer — leaves it unchanged, which is
    why sweeps conserve it.) -/
theorem regSum_ne_of_single_change {w : Nat} {L : List ι} (hL : L.Nodup) {F G : ι → BitVec w}
    {v : ι} (hv : v ∈ L) (hother : ∀ k, k ≠ v → G k = F k) (hne : G v ≠ F v) :
    Machine.regSum L G ≠ Machine.regSum L F := by
  intro h
  have hupd : sumOver L (fun i => (G i).toNat) + (F v).toNat =
      sumOver L (fun i => (F i).toNat) + (G v).toNat :=
    sumOver_update_one hL hv (fun k hk => by
      show (G k).toNat = (F k).toNat
      rw [hother k hk])
  rw [Machine.regSum_eq_reg, Machine.regSum_eq_reg] at h
  have e := congrArg (Machine.reg w) hupd
  rw [Machine.reg_add, Machine.reg_add, h, Machine.reg_toNat, Machine.reg_toNat,
    BitVec.add_comm (Machine.reg w _) (F v), BitVec.add_comm (Machine.reg w _) (G v)] at e
  have e2 := congrArg (fun z => z - Machine.reg w (sumOver L fun i => (F i).toNat)) e
  simp only [BitVec.add_sub_cancel] at e2
  exact hne e2.symm

/-! ## The running example -/

open CosmicCovenant.Examples in
/-- Running example: one sweep dissipates `392 = 2·14·(28 − 14)`, taking the excess from
    `416` to `24`; the moved volume is `14` and the squared volume `196 ≤ 416 / 2`. -/
theorem ex_running_balance :
    sweepDissipation 10 sched F0 = 392 ∧ sweepVolume 10 sched F0 = 14 ∧
      sweepTraffic 10 sched F0 = 196 ∧
      excessPotential pop (sweep 10 sched F0) + sweepDissipation 10 sched F0 =
        excessPotential pop F0 := by
  decide

/-- Minimal sanction for `B = 5`, `S = 4`: `4` in the last round (`r = 0`), `0` before. -/
theorem ex_minimal_sanction :
    (List.range 4).map (fun r => 4 - r * 5) = [4, 0, 0, 0] := by
  decide

end CosmicCovenant.Design
