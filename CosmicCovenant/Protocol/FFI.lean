import CosmicCovenant.Protocol.Network
import CosmicCovenant.Abstract.Residues

/-!
# Mutual aid on fixed-width words, and the names of the C functions

`MachineWord W` describes a type whose values are exactly the numbers `0 ≤ n < 2 ^ bits` (`toNat` is
bounded, `ofNat` reduces modulo `2 ^ bits`, and `ofNat ∘ toNat = id`).

* `routeAidSpec` and `routeAidDonorSpec` compute what the receiver and the giver hold after one
  move. For every input their results, read as numbers, are given by the formulas on `ℕ`
  (`routeAidSpec_toNat_eq`, `routeAidDonorSpec_toNat_eq`); applied to a whole state they are one
  mutual-aid step with a shock (`routeShockStep_toNat`).
* If every value starts at or above the floor, a whole schedule on words, without shocks, does what
  `Abstract.sweep` does on numbers (`iter_routeSweep_eq`).
* Below the floor it does not. The result for the receiver is never below the floor, so a receiver
  that is still short of it after the move is lifted to it, by units that nobody gives
  (`routeAid_pair_total_lift`). With floor 5, holdings of 3 and 0 become 3 and 5, while
  `Abstract.sweep` leaves them alone.
* `guardToolCallSpec` compares eleven numbers that the caller supplies (`guardToolCallSpec_iff`). It
  knows nothing about the call they are said to describe.

**The C code.** `ccpGuardToolCall`, `ccpRouteAid` and `ccpRouteAidDonor` are definitions in Lean. The
attribute `@[extern]` tells the compiler to call a C function of the given name in their place. No
theorem here speaks of the C functions; that they agree with the Lean definitions is tested by
`DiffTest.lean` and, by way of a copy of the definitions written by hand in C, checked by CBMC.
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

/-- Eight comparisons between numbers that the caller supplies: what is held now (`current_f`) and how
    much of it the call would use up (`impact_delta`), with the floor `f_min`; the harm so far
    (`current_harm`) and a possible further `shock`, with the limits `h_max` and `xi_max` and the
    buffer `gamma`; the benefit, gain and penalty `b`, `s`, `p` of the game in `Protocol.Game`. -/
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

/-- What is handed over, capped also by what the receiver's word has room for. -/
def effectiveTransfer {W : Type} [MachineWord W] (donor_f recipient_f f_min : W) : Nat :=
  let df := MachineWord.toNat donor_f
  let rf := MachineWord.toNat recipient_f
  let fm := MachineWord.toNat f_min
  min (min (df - fm) (Abstract.halfGap df rf)) (maxWord (W := W) - rf)

/-- What the receiver holds after the move and the shock. It is never below the floor. -/
def routeAidSpec {W : Type} [MachineWord W] (donor_f recipient_f shock f_min gamma : W) : W :=
  let rf := MachineWord.toNat recipient_f
  let fm := MachineWord.toNat f_min
  let net_shock := MachineWord.toNat shock - MachineWord.toNat gamma
  MachineWord.ofNat (max fm (rf + effectiveTransfer donor_f recipient_f f_min - net_shock))

/-- What the giver holds after the move. -/
def routeAidDonorSpec {W : Type} [MachineWord W] (donor_f recipient_f f_min : W) : W :=
  MachineWord.ofNat (MachineWord.toNat donor_f - effectiveTransfer donor_f recipient_f f_min)

/-- What it means that the guard passes. -/
theorem guardToolCallSpec_iff {W : Type} [MachineWord W]
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : W) :
    guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma =
        true ↔
      MachineWord.toNat f_min + MachineWord.toNat impact_delta ≤ MachineWord.toNat current_f ∧
      MachineWord.toNat current_harm + MachineWord.toNat shock ≤
        MachineWord.toNat h_max + MachineWord.toNat gamma ∧
      MachineWord.toNat shock ≤ MachineWord.toNat xi_max ∧
      MachineWord.toNat s ≤ MachineWord.toNat p ∧
      MachineWord.toNat current_harm + MachineWord.toNat shock < 2 ^ MachineWord.bits (W := W) ∧
      MachineWord.toNat b + MachineWord.toNat s < 2 ^ MachineWord.bits (W := W) := by
  simp only [guardToolCallSpec, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2, h3, h4, h5, _, h7, h8⟩
    exact ⟨by omega, by omega, h8, h7, h2, h3⟩
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by omega, h5, h6, by omega, by omega, by omega, h4, h3⟩

/-- The guard without its sixth test `(b + s) - p ≤ b`, which follows from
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

/-- Leaving out the sixth test does not change the guard. -/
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

/-- The cap never matters: what is handed over is the amount of the guarded move on `ℕ`. -/
theorem effectiveTransfer_eq_unbounded {W : Type} [MachineWord W]
    (donor_f recipient_f f_min : W) :
    effectiveTransfer donor_f recipient_f f_min =
      min (MachineWord.toNat donor_f - MachineWord.toNat f_min)
        (Abstract.halfGap (MachineWord.toNat donor_f) (MachineWord.toNat recipient_f)) := by
  simp only [effectiveTransfer, maxWord]
  exact Abstract.cap_inactive (MachineWord.toNat_lt donor_f)

/-- The receiver's word, read as a number, for every input. -/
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

/-- The giver's word, read as a number, for every input. -/
theorem routeAidDonorSpec_toNat_eq {W : Type} [MachineWord W]
    (donor_f recipient_f f_min : W) :
    MachineWord.toNat (routeAidDonorSpec donor_f recipient_f f_min) =
      MachineWord.toNat donor_f -
        min (MachineWord.toNat donor_f - MachineWord.toNat f_min)
          (Abstract.halfGap (MachineWord.toNat donor_f) (MachineWord.toNat recipient_f)) := by
  simp only [routeAidDonorSpec, effectiveTransfer_eq_unbounded, MachineWord.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (MachineWord.toNat_lt donor_f))

/-- The result for the receiver is never below the floor, by definition. -/
theorem routeAidSpec_floor {W : Type} [MachineWord W]
    (donor_f recipient_f shock f_min gamma : W) :
    MachineWord.toNat f_min ≤
      MachineWord.toNat (routeAidSpec donor_f recipient_f shock f_min gamma) := by
  rw [routeAidSpec_toNat_eq]
  exact Nat.le_max_left _ _

/-- If the buffer covers the shock, the pair's total goes up by exactly what the receiver still lacks
    to the floor after the move: units that nobody gives. -/
theorem routeAid_pair_total_lift {W : Type} [MachineWord W]
    (donor_f recipient_f shock f_min gamma : W)
    (hHeal : MachineWord.toNat shock ≤ MachineWord.toNat gamma) :
    MachineWord.toNat (routeAidDonorSpec donor_f recipient_f f_min) +
        MachineWord.toNat (routeAidSpec donor_f recipient_f shock f_min gamma) =
      MachineWord.toNat donor_f + MachineWord.toNat recipient_f +
        (MachineWord.toNat f_min - (MachineWord.toNat recipient_f +
          effectiveTransfer donor_f recipient_f f_min)) := by
  rw [effectiveTransfer_eq_unbounded, routeAidDonorSpec_toNat_eq, routeAidSpec_toNat_eq]
  have h := Abstract.two_halfGap_le (MachineWord.toNat donor_f) (MachineWord.toNat recipient_f)
  omega

/-- If the receiver is at or above the floor and the buffer covers the shock, the pair keeps its
    total. -/
theorem routeAid_pair_total {W : Type} [MachineWord W]
    (donor_f recipient_f shock f_min gamma : W)
    (hRecFloor : MachineWord.toNat f_min ≤ MachineWord.toNat recipient_f)
    (hHeal     : MachineWord.toNat shock ≤ MachineWord.toNat gamma) :
    MachineWord.toNat (routeAidDonorSpec donor_f recipient_f f_min) +
        MachineWord.toNat (routeAidSpec donor_f recipient_f shock f_min gamma) =
      MachineWord.toNat donor_f + MachineWord.toNat recipient_f := by
  rw [routeAid_pair_total_lift donor_f recipient_f shock f_min gamma hHeal]
  omega

-- ------------------------------------------------------------------------------
-- Whole states
-- ------------------------------------------------------------------------------

section Refinement

open CosmicCovenant.Abstract

variable {W : Type} [MachineWord W] {ι : Type u} [DecidableEq ι]

/-- One move with a shock on a whole state of words, for the route `u → v`. -/
def routeShockStep (f_min shock gamma : W) (F : ι → W) (u v : ι) : ι → W :=
  fun k =>
    if k = u then routeAidDonorSpec (F u) (F v) f_min
    else if k = v then routeAidSpec (F u) (F v) shock f_min gamma
    else F k

/-- **One step, every input.** For `u ≠ v`, `routeShockStep` read as numbers is one mutual-aid step
    with a shock. No account need be at the floor, and the shock may exceed the buffer. -/
theorem routeShockStep_toNat (f_min shock gamma : W) (F : ι → W) {u v : ι} (hNe : u ≠ v) :
    (fun k => MachineWord.toNat (routeShockStep f_min shock gamma F u v k)) =
      Network.mutualAidShockStep (MachineWord.toNat f_min) (MachineWord.toNat shock)
        (MachineWord.toNat gamma) (fun i => MachineWord.toNat (F i)) u v := by
  funext k
  show MachineWord.toNat (routeShockStep f_min shock gamma F u v k) =
    perturbedShift _ _ _ _ u v k
  unfold routeShockStep
  by_cases hku : k = u
  · rw [if_pos' hku, perturbedShift_other _ _ _ _ _ _ (fun h => hNe (hku.symm.trans h)), hku,
      guardedShift_source, routeAidDonorSpec_toNat_eq]
    rfl
  · by_cases hkv : k = v
    · rw [if_neg' hku, if_pos' hkv, hkv, routeAidSpec_toNat_eq, perturbedShift_target,
        guardedShift_target _ _ hNe]
      rfl
    · rw [if_neg' hku, if_neg' hkv, perturbedShift_other _ _ _ _ _ _ hkv,
        guardedShift_other _ _ _ _ hku hkv]

/-- One move without a shock on a whole state of words, for the route `u → v`. -/
def routeStep (f_min : W) (F : ι → W) (u v : ι) : ι → W :=
  fun k =>
    if k = u then routeAidDonorSpec (F u) (F v) f_min
    else if k = v then
      routeAidSpec (F u) (F v) (MachineWord.ofNat 0) f_min (MachineWord.ofNat 0)
    else F k

/-- The moves of a schedule on words, one after another. -/
def routeSweep (f_min : W) : List (ι × ι) → (ι → W) → (ι → W)
  | [], F => F
  | (u, v) :: rest, F => routeSweep f_min rest (routeStep f_min F u v)

/-- If every value is at or above the floor, one move on words, read as numbers, is one guarded
    move. -/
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

/-- If every value starts at or above the floor, a sweep on words, read as numbers, is a sweep on
    numbers. -/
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

/-- The same for any number of sweeps. -/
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

/-- If every value starts at or above the floor, a sweep on words keeps the total, for every width. -/
theorem routeSweep_sumOver_toNat {L : List ι} (hL : L.Nodup) (f_min : W) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → W)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) :
    sumOver L (fun k => MachineWord.toNat (routeSweep f_min pairs F k)) =
      sumOver L (fun i => MachineWord.toNat (F i)) := by
  rw [routeSweep_toNat f_min pairs F hF]
  exact sweep_sumOver hL _ pairs hS _

/-- If every value starts at or above the floor, then for every width the state on words is balanced
    from sweep `E / 2` on, with `E` the starting excess: every scheduled giver holds at most one unit
    more than its receiver. -/
theorem routeSweep_reaches_balanced {L : List ι} (hL : L.Nodup) (f_min : W)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (F : ι → W)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) {k : Nat}
    (hk : excessPotential L (fun i => MachineWord.toNat (F i)) / 2 ≤ k) :
    ∀ e ∈ pairs,
      MachineWord.toNat (iter (routeSweep f_min pairs) k F e.1) ≤
        MachineWord.toNat (iter (routeSweep f_min pairs) k F e.2) + 1 := by
  intro e he
  have h := sweep_reaches_balanced hL (MachineWord.toNat f_min) pairs hS
    (fun i => MachineWord.toNat (F i)) (fun i _ => hF i) hk e he
  rw [← iter_routeSweep_toNat f_min pairs k F hF] at h
  exact h

/-- **Words and numbers agree.** If every value starts at or above the floor, then after any number
    of sweeps each word is `ofNat` of the number that the sweeps on `ℕ` give. -/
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

/-- If every value is at or above the floor, a sweep leaves a state of words unchanged exactly when
    the sweep on `ℕ` leaves its numbers unchanged. -/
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
-- Definitions that compiled code replaces by calls of C functions
-- ------------------------------------------------------------------------------

/-- In Lean this is `guardToolCallSpec`; compiled code calls the C function `ccp_guard_tool_call`. -/
@[extern "ccp_guard_tool_call"]
def ccpGuardToolCall
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : USize) : Bool :=
  guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma

/-- In Lean this is `routeAidSpec`; compiled code calls the C function `ccp_route_aid`. -/
@[extern "ccp_route_aid"]
def ccpRouteAid (donor_f recipient_f shock f_min gamma : USize) : USize :=
  routeAidSpec donor_f recipient_f shock f_min gamma

/-- In Lean this is `routeAidDonorSpec`; compiled code calls the C function `ccp_route_aid_donor`. -/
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
