import CosmicCovenant.Protocol.Network
import CosmicCovenant.Abstract.Residues

/-!
# Fixed-width residue representations and the C ABI

`MachineWord W` describes a type whose values are exactly the residues `0 ≤ n < 2 ^ bits`
(`toNat` is bounded, `ofNat` reduces modulo `2 ^ bits`, and `ofNat ∘ toNat = id`).

* The pairwise updates `routeAidSpec` / `routeAidDonorSpec` read through `toNat` are the
  unbounded `ℕ` updates (`Abstract.Residues`): no value wraps around.
* Whole-state execution `routeSweep` equals the abstract `sweep`, as states of `W`.
* The C entry points are `@[extern]` definitions whose Lean bodies are the specifications.
-/

universe u

namespace CosmicCovenant.FFI

/-- A type whose values are the residues `0 ≤ n < 2 ^ bits`. -/
class MachineWord (W : Type) where
  bits        : Nat
  toNat       : W → Nat
  ofNat       : Nat → W
  toNat_lt    : ∀ x : W, toNat x < 2 ^ bits
  toNat_ofNat : ∀ n : Nat, toNat (ofNat n) = n % (2 ^ bits)
  ofNat_toNat : ∀ x : W, ofNat (toNat x) = x

theorem MachineWord.toNat_injective {W : Type} [MachineWord W] {x y : W}
    (h : MachineWord.toNat x = MachineWord.toNat y) : x = y := by
  rw [← MachineWord.ofNat_toNat x, ← MachineWord.ofNat_toNat y, h]

def maxWord {W : Type} [MachineWord W] : Nat := 2 ^ (MachineWord.bits (W := W)) - 1

private theorem bitVec_ofNat_toNat {w : Nat} (bv : BitVec w) : BitVec.ofNat w bv.toNat = bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt bv.isLt

instance : MachineWord UInt64 where
  bits          := 64
  toNat         := UInt64.toNat
  ofNat         := UInt64.ofNat
  toNat_lt x    := x.toBitVec.isLt
  toNat_ofNat _ := rfl
  ofNat_toNat x := by
    rcases x with ⟨bv⟩
    show (⟨BitVec.ofNat 64 bv.toNat⟩ : UInt64) = ⟨bv⟩
    rw [bitVec_ofNat_toNat]

instance : MachineWord UInt32 where
  bits          := 32
  toNat         := UInt32.toNat
  ofNat         := UInt32.ofNat
  toNat_lt x    := x.toBitVec.isLt
  toNat_ofNat _ := rfl
  ofNat_toNat x := by
    rcases x with ⟨bv⟩
    show (⟨BitVec.ofNat 32 bv.toNat⟩ : UInt32) = ⟨bv⟩
    rw [bitVec_ofNat_toNat]

instance : MachineWord USize where
  bits          := System.Platform.numBits
  toNat         := USize.toNat
  ofNat         := USize.ofNat
  toNat_lt x    := x.toBitVec.isLt
  toNat_ofNat _ := rfl
  ofNat_toNat x := by
    rcases x with ⟨bv⟩
    show (⟨BitVec.ofNat System.Platform.numBits bv.toNat⟩ : USize) = ⟨bv⟩
    rw [bitVec_ofNat_toNat]

/-- Admissibility check computed on residues. -/
def guardToolCallSpec {W : Type} [MachineWord W]
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : W) : Bool :=
  let cf := MachineWord.toNat current_f
  let ch := MachineWord.toNat current_harm
  let id := MachineWord.toNat impact_delta
  let sh := MachineWord.toNat shock
  let bn := MachineWord.toNat b
  let sn := MachineWord.toNat s
  let pn := MachineWord.toNat p
  let fm := MachineWord.toNat f_min
  let hm := MachineWord.toNat h_max
  let xm := MachineWord.toNat xi_max
  let gm := MachineWord.toNat gamma
  let limit := 2 ^ (MachineWord.bits (W := W))
  decide (
    id ≤ cf ∧
    ch + sh < limit ∧
    bn + sn < limit ∧
    fm ≤ cf - id ∧
    (ch + sh) - gm ≤ hm ∧
    (bn + sn) - pn ≤ bn ∧
    sn ≤ pn ∧
    sh ≤ xm)

/-- Shift amount capped additionally by the target's headroom `maxWord - rf`. -/
def effectiveTransfer {W : Type} [MachineWord W] (donor_f recipient_f f_min : W) : Nat :=
  let df := MachineWord.toNat donor_f
  let rf := MachineWord.toNat recipient_f
  let fm := MachineWord.toNat f_min
  min (min (df - fm) (Abstract.halfGap df rf)) (maxWord (W := W) - rf)

/-- Target update on residues. -/
def routeAidSpec {W : Type} [MachineWord W] (donor_f recipient_f shock f_min gamma : W) : W :=
  let rf := MachineWord.toNat recipient_f
  let fm := MachineWord.toNat f_min
  let net_shock := MachineWord.toNat shock - MachineWord.toNat gamma
  MachineWord.ofNat (max fm (rf + effectiveTransfer donor_f recipient_f f_min - net_shock))

/-- Source update on residues. -/
def routeAidDonorSpec {W : Type} [MachineWord W] (donor_f recipient_f f_min : W) : W :=
  MachineWord.ofNat (MachineWord.toNat donor_f - effectiveTransfer donor_f recipient_f f_min)

/-- Passing the guard implies the stage-game equilibrium condition. -/
theorem guardToolCallSpec_nash {W : Type} [MachineWord W]
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : W)
    (hOk : guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max
      xi_max gamma = true) :
    CosmicCovenant.payoff .Defect .Care
        (MachineWord.toNat b) (MachineWord.toNat s) (MachineWord.toNat p) ≤
      CosmicCovenant.payoff .Care .Care
        (MachineWord.toNat b) (MachineWord.toNat s) (MachineWord.toNat p) := by
  simp only [guardToolCallSpec, decide_eq_true_eq] at hOk
  exact CosmicCovenant.care_nash_equilibrium hOk.2.2.2.2.2.2.1

/-- The guard without its redundant sixth conjunct `(b + s) - p ≤ b`, which follows from
    `s ≤ p`. -/
def guardToolCallSimple {W : Type} [MachineWord W]
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : W) : Bool :=
  let cf := MachineWord.toNat current_f
  let ch := MachineWord.toNat current_harm
  let id := MachineWord.toNat impact_delta
  let sh := MachineWord.toNat shock
  let bn := MachineWord.toNat b
  let sn := MachineWord.toNat s
  let pn := MachineWord.toNat p
  let fm := MachineWord.toNat f_min
  let hm := MachineWord.toNat h_max
  let xm := MachineWord.toNat xi_max
  let gm := MachineWord.toNat gamma
  let limit := 2 ^ (MachineWord.bits (W := W))
  decide (
    id ≤ cf ∧
    ch + sh < limit ∧
    bn + sn < limit ∧
    fm ≤ cf - id ∧
    (ch + sh) - gm ≤ hm ∧
    sn ≤ pn ∧
    sh ≤ xm)

/-- Removing the redundant conjunct does not change the guard. -/
theorem guardToolCallSpec_eq_simple {W : Type} [MachineWord W]
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : W) :
    guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma =
      guardToolCallSimple current_f current_harm impact_delta shock b s p f_min h_max xi_max
        gamma := by
  simp only [guardToolCallSpec, guardToolCallSimple]
  apply decide_eq_decide.mpr
  constructor
  · intro ⟨h1, h2, h3, h4, h5, _, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h7, h8⟩
  · intro ⟨h1, h2, h3, h4, h5, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, by omega, h7, h8⟩

/-- The headroom cap never binds (`Abstract.cap_inactive`). -/
theorem effectiveTransfer_eq_unbounded {W : Type} [MachineWord W]
    (donor_f recipient_f f_min : W) :
    effectiveTransfer donor_f recipient_f f_min =
      min (MachineWord.toNat donor_f - MachineWord.toNat f_min)
        (Abstract.halfGap (MachineWord.toNat donor_f) (MachineWord.toNat recipient_f)) := by
  simp only [effectiveTransfer, maxWord]
  exact Abstract.cap_inactive (MachineWord.toNat_lt donor_f)

/-- Residue semantics coincide with `ℕ` semantics for the target update. -/
theorem routeAidSpec_toNat_eq {W : Type} [MachineWord W]
    (donor_f recipient_f shock f_min gamma : W) :
    MachineWord.toNat (routeAidSpec donor_f recipient_f shock f_min gamma) =
      max (MachineWord.toNat f_min)
        (MachineWord.toNat recipient_f +
            min (MachineWord.toNat donor_f - MachineWord.toNat f_min)
              (Abstract.halfGap (MachineWord.toNat donor_f) (MachineWord.toNat recipient_f)) -
          (MachineWord.toNat shock - MachineWord.toNat gamma)) := by
  simp only [routeAidSpec, effectiveTransfer_eq_unbounded, MachineWord.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Abstract.shifted_target_lt (MachineWord.toNat_lt donor_f)
    (MachineWord.toNat_lt recipient_f) (MachineWord.toNat_lt f_min))

/-- Residue semantics coincide with `ℕ` semantics for the source update. -/
theorem routeAidDonorSpec_toNat_eq {W : Type} [MachineWord W]
    (donor_f recipient_f f_min : W) :
    MachineWord.toNat (routeAidDonorSpec donor_f recipient_f f_min) =
      MachineWord.toNat donor_f -
        min (MachineWord.toNat donor_f - MachineWord.toNat f_min)
          (Abstract.halfGap (MachineWord.toNat donor_f) (MachineWord.toNat recipient_f)) := by
  simp only [routeAidDonorSpec, effectiveTransfer_eq_unbounded, MachineWord.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (MachineWord.toNat_lt donor_f))

/-- The target update never returns a value below the floor. -/
theorem routeAidSpec_floor {W : Type} [MachineWord W]
    (donor_f recipient_f shock f_min gamma : W) :
    MachineWord.toNat f_min ≤
      MachineWord.toNat (routeAidSpec donor_f recipient_f shock f_min gamma) := by
  rw [routeAidSpec_toNat_eq]
  exact Nat.le_max_left _ _

/-- The pair total is preserved on residues of any width when the buffer absorbs the shock. -/
theorem routeAid_pair_total {W : Type} [MachineWord W]
    (donor_f recipient_f shock f_min gamma : W)
    (hRecFloor : MachineWord.toNat f_min ≤ MachineWord.toNat recipient_f)
    (hHeal     : MachineWord.toNat shock ≤ MachineWord.toNat gamma) :
    MachineWord.toNat (routeAidDonorSpec donor_f recipient_f f_min) +
        MachineWord.toNat (routeAidSpec donor_f recipient_f shock f_min gamma) =
      MachineWord.toNat donor_f + MachineWord.toNat recipient_f := by
  rw [routeAidDonorSpec_toNat_eq, routeAidSpec_toNat_eq]
  exact Abstract.pair_total_preserved _ _ _ _ _ hRecFloor hHeal

/-- The target update equals the abstract mutual-aid step at the recipient. -/
theorem routeAidSpec_eq_mutualAidStep {W : Type} [MachineWord W] {ι : Type u} [DecidableEq ι]
    (u v : ι) (hNe : u ≠ v) (F : ι → W) (shock f_min gamma : W)
    (hFloor : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i))
    (hHeal : MachineWord.toNat shock ≤ MachineWord.toNat gamma) :
    MachineWord.toNat (routeAidSpec (F u) (F v) shock f_min gamma) =
      CosmicCovenant.Network.mutualAidStep
        (MachineWord.toNat f_min) (fun i => MachineWord.toNat (F i)) u v v := by
  have hv := hFloor v
  rw [routeAidSpec_toNat_eq]
  simp only [CosmicCovenant.Network.mutualAidStep,
    Abstract.guardedShift_target (MachineWord.toNat f_min) (fun i => MachineWord.toNat (F i)) hNe,
    Abstract.shiftAmount]
  omega

-- ------------------------------------------------------------------------------
-- Whole-state refinement: residue execution equals the abstract dynamics
-- ------------------------------------------------------------------------------

section Refinement

open CosmicCovenant.Abstract

variable {W : Type} [MachineWord W] {ι : Type u} [DecidableEq ι]

/-- Shock-free residue update of a whole state for the route `u → v`. -/
def routeStep (f_min : W) (F : ι → W) (u v : ι) : ι → W :=
  fun k =>
    if k = u then routeAidDonorSpec (F u) (F v) f_min
    else if k = v then
      routeAidSpec (F u) (F v) (MachineWord.ofNat 0) f_min (MachineWord.ofNat 0)
    else F k

/-- Residue execution of a whole routing schedule. -/
def routeSweep (f_min : W) : List (ι × ι) → (ι → W) → (ι → W)
  | [], F => F
  | (u, v) :: rest, F => routeSweep f_min rest (routeStep f_min F u v)

/-- One residue step, read through `toNat`, is exactly one abstract guarded shift. -/
theorem routeStep_toNat (f_min : W) (F : ι → W) (u v : ι)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) (k : ι) :
    MachineWord.toNat (routeStep f_min F u v k) =
      guardedShift (MachineWord.toNat f_min) (fun i => MachineWord.toNat (F i)) u v k := by
  have hZero : MachineWord.toNat (MachineWord.ofNat 0 : W) = 0 := by
    rw [MachineWord.toNat_ofNat, Nat.zero_mod]
  unfold routeStep
  by_cases hku : k = u
  · rw [if_pos' hku, hku, routeAidDonorSpec_toNat_eq]
    unfold guardedShift
    rw [shift_source]
    rfl
  · by_cases hkv : k = v
    · have huv : u ≠ v := fun h => hku (hkv.trans h.symm)
      have hv := hF v
      rw [if_neg' hku, if_pos' hkv, hkv, routeAidSpec_toNat_eq, hZero,
        guardedShift_target _ _ huv]
      simp only [shiftAmount, Nat.sub_self]
      omega
    · rw [if_neg' hku, if_neg' hkv]
      unfold guardedShift
      rw [shift_other _ u v _ hku hkv]

theorem routeStep_floor (f_min : W) (F : ι → W) (u v : ι)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) :
    ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (routeStep f_min F u v i) := by
  intro i
  rw [routeStep_toNat f_min F u v hF i]
  exact guardedShift_lower_bound _ _ hF u v i

/-- A residue sweep, read through `toNat`, is exactly the abstract sweep. -/
theorem routeSweep_toNat (f_min : W) :
    ∀ (pairs : List (ι × ι)) (F : ι → W),
      (∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) →
      (fun k => MachineWord.toNat (routeSweep f_min pairs F k)) =
        sweep (MachineWord.toNat f_min) pairs (fun i => MachineWord.toNat (F i))
  | [], _, _ => rfl
  | (u, v) :: rest, F, hF => by
      show (fun k => MachineWord.toNat (routeSweep f_min rest (routeStep f_min F u v) k)) =
        sweep (MachineWord.toNat f_min) rest
          (guardedShift (MachineWord.toNat f_min) (fun i => MachineWord.toNat (F i)) u v)
      rw [routeSweep_toNat f_min rest _ (routeStep_floor f_min F u v hF),
        show (fun i => MachineWord.toNat (routeStep f_min F u v i)) =
          guardedShift (MachineWord.toNat f_min) (fun i => MachineWord.toNat (F i)) u v
          from funext (routeStep_toNat f_min F u v hF)]

theorem routeSweep_floor (f_min : W) :
    ∀ (pairs : List (ι × ι)) (F : ι → W),
      (∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) →
      ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (routeSweep f_min pairs F i)
  | [], _, hF => hF
  | (u, v) :: rest, F, hF =>
      routeSweep_floor f_min rest (routeStep f_min F u v) (routeStep_floor f_min F u v hF)

/-- Iterated residue sweeps, read through `toNat`, are exactly iterated abstract sweeps. -/
theorem iter_routeSweep_toNat (f_min : W) (pairs : List (ι × ι)) :
    ∀ (k : Nat) (F : ι → W),
      (∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) →
      (fun i => MachineWord.toNat (iter (routeSweep f_min pairs) k F i)) =
        iter (sweep (MachineWord.toNat f_min) pairs) k (fun i => MachineWord.toNat (F i))
  | 0, _, _ => rfl
  | k + 1, F, hF => by
      show (fun i => MachineWord.toNat (iter (routeSweep f_min pairs) k
          (routeSweep f_min pairs F) i)) =
        iter (sweep (MachineWord.toNat f_min) pairs) k
          (sweep (MachineWord.toNat f_min) pairs (fun i => MachineWord.toNat (F i)))
      rw [iter_routeSweep_toNat f_min pairs k _ (routeSweep_floor f_min pairs F hF),
        routeSweep_toNat f_min pairs F hF]

/-- Residue execution conserves the total on `L`, for every register width. -/
theorem routeSweep_sumOver_toNat {L : List ι} (hL : L.Nodup) (f_min : W) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → W)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) :
    sumOver L (fun k => MachineWord.toNat (routeSweep f_min pairs F k)) =
      sumOver L (fun i => MachineWord.toNat (F i)) := by
  rw [routeSweep_toNat f_min pairs F hF]
  exact sweep_sumOver hL _ pairs hS _

/-- Residue execution reaches a balanced state within half the excess energy, for every
    register width; along the way no value wraps around (the `toNat` images coincide with
    the unbounded dynamics). -/
theorem routeSweep_reaches_balanced {L : List ι} (hL : L.Nodup) (f_min : W)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (F : ι → W)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) :
    ∃ k, k ≤ excessPotential L (fun i => MachineWord.toNat (F i)) / 2 ∧
      ∀ e ∈ pairs,
        MachineWord.toNat (iter (routeSweep f_min pairs) k F e.1) ≤
          MachineWord.toNat (iter (routeSweep f_min pairs) k F e.2) + 1 := by
  obtain ⟨k, hk, hfix⟩ := sweep_stabilises_excess hL (MachineWord.toNat f_min) pairs hS
    (fun i => MachineWord.toNat (F i))
  have hEq := iter_routeSweep_toNat f_min pairs k F hF
  have hFloor := iter_preserves (sweep (MachineWord.toNat f_min) pairs)
    (fun g => ∀ i, MachineWord.toNat f_min ≤ g i)
    (sweep_lower_bound _ pairs) k _ hF
  have hBal := (sweep_eq_self_iff_balanced hL _ pairs hS _ hFloor).1 hfix
  refine ⟨k, hk, fun e he => ?_⟩
  have h := hBal e he
  rw [← hEq] at h
  exact h

/-- **Refinement.** Iterated residue sweeps are exactly iterated abstract sweeps, as states of
    `W`: each register holds `ofNat` of the unbounded value. -/
theorem iter_routeSweep_eq (f_min : W) (pairs : List (ι × ι)) (k : Nat) (F : ι → W)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) :
    iter (routeSweep f_min pairs) k F =
      fun i => MachineWord.ofNat
        (iter (sweep (MachineWord.toNat f_min) pairs) k (fun j => MachineWord.toNat (F j)) i) := by
  funext i
  have h : MachineWord.toNat (iter (routeSweep f_min pairs) k F i) =
      iter (sweep (MachineWord.toNat f_min) pairs) k (fun j => MachineWord.toNat (F j)) i :=
    congrFun (iter_routeSweep_toNat f_min pairs k F hF) i
  show iter (routeSweep f_min pairs) k F i =
    MachineWord.ofNat
      (iter (sweep (MachineWord.toNat f_min) pairs) k (fun j => MachineWord.toNat (F j)) i)
  rw [← h, MachineWord.ofNat_toNat]

/-- A residue state is fixed by a residue sweep exactly when its `toNat` image is fixed by the
    abstract sweep. -/
theorem routeSweep_eq_self_iff (f_min : W) (pairs : List (ι × ι)) (F : ι → W)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) :
    routeSweep f_min pairs F = F ↔
      sweep (MachineWord.toNat f_min) pairs (fun i => MachineWord.toNat (F i)) =
        fun i => MachineWord.toNat (F i) := by
  rw [← routeSweep_toNat f_min pairs F hF]
  constructor
  · intro h
    rw [h]
  · intro h
    funext i
    exact MachineWord.toNat_injective (congrFun h i)

end Refinement

-- ------------------------------------------------------------------------------
-- C ABI: each extern symbol is defined by its specification
-- ------------------------------------------------------------------------------

/-- C entry point; its Lean definition is `guardToolCallSpec`. -/
@[extern "ccp_guard_tool_call"]
def ccpGuardToolCall
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : USize) : Bool :=
  guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma

/-- C entry point; its Lean definition is `routeAidSpec`. -/
@[extern "ccp_route_aid"]
def ccpRouteAid (donor_f recipient_f shock f_min gamma : USize) : USize :=
  routeAidSpec donor_f recipient_f shock f_min gamma

/-- C entry point; its Lean definition is `routeAidDonorSpec`. -/
@[extern "ccp_route_aid_donor"]
def ccpRouteAidDonor (donor_f recipient_f f_min : USize) : USize :=
  routeAidDonorSpec donor_f recipient_f f_min

theorem ccpGuardToolCall_eq
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : USize) :
    ccpGuardToolCall current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma =
      guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max xi_max
        gamma := rfl

theorem ccpRouteAid_eq (donor_f recipient_f shock f_min gamma : USize) :
    ccpRouteAid donor_f recipient_f shock f_min gamma =
      routeAidSpec donor_f recipient_f shock f_min gamma := rfl

theorem ccpRouteAidDonor_eq (donor_f recipient_f f_min : USize) :
    ccpRouteAidDonor donor_f recipient_f f_min = routeAidDonorSpec donor_f recipient_f f_min :=
  rfl

theorem ccpGuardToolCall_nash
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : USize)
    (hOk : ccpGuardToolCall current_f current_harm impact_delta shock b s p f_min h_max
      xi_max gamma = true) :
    CosmicCovenant.payoff .Defect .Care b.toNat s.toNat p.toNat ≤
      CosmicCovenant.payoff .Care .Care b.toNat s.toNat p.toNat :=
  guardToolCallSpec_nash _ _ _ _ _ _ _ _ _ _ _ hOk

theorem ccpRouteAid_floor (donor_f recipient_f shock f_min gamma : USize) :
    f_min.toNat ≤ (ccpRouteAid donor_f recipient_f shock f_min gamma).toNat :=
  routeAidSpec_floor donor_f recipient_f shock f_min gamma

theorem ccpRouteAid_pair_total (donor_f recipient_f shock f_min gamma : USize)
    (hRecFloor : f_min.toNat ≤ recipient_f.toNat) (hHeal : shock.toNat ≤ gamma.toNat) :
    (ccpRouteAidDonor donor_f recipient_f f_min).toNat +
        (ccpRouteAid donor_f recipient_f shock f_min gamma).toNat =
      donor_f.toNat + recipient_f.toNat :=
  routeAid_pair_total donor_f recipient_f shock f_min gamma hRecFloor hHeal

end CosmicCovenant.FFI
