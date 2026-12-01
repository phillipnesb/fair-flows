import CosmicCovenant.Protocol.FFI
import CosmicCovenant.Abstract.Sweep
import CosmicCovenant.Abstract.Averaging

/-!
# Machine arithmetic on `w`-bit registers

The dynamics written with register operations only — subtraction, addition, comparison and a
one-bit right shift on `BitVec w` — exactly as `c/ccp.c` computes them. Every operation is
proved equal to its `ℕ` counterpart for **every** width `w`, so no register ever wraps around.

* Primitives: wrap-around laws, truncated subtraction `tsub`, halving `halve = (· >>> 1)`,
  `bmin`, `bmax`, and the overflow test `addFits x y ↔ x + y < 2^w`.
* `halfGapBV`, `shiftAmountBV`, `effectiveTransferBV`, `routeAidBV`, `routeAidDonorBV`,
  `guardBV`: bit-level versions of the protocol arithmetic, equal to the `ℕ` specifications.
* Bridges: for `UInt64`, `UInt32` and `USize` the specifications *are* these bit-level
  programs; in particular the C entry points `ccpRouteAid`, `ccpRouteAidDonor`.
* Register states: `guardedShiftBV`, `sweepBV` read through `toNat` are exactly the abstract
  `guardedShift`, `sweep` — for every state, with no lower-bound hypothesis.
* Wrap-around identities: reading numbers into registers (`reg w n = n mod 2^w`) respects `+`,
  `×` and non-borrowing `−`, so the library's *equations* hold verbatim in `w`-bit arithmetic
  even when intermediate values overflow; a wrap-around checksum of all registers is conserved.
-/

universe u

namespace CosmicCovenant.Machine

open CosmicCovenant.Abstract CosmicCovenant.FFI

section Primitives

variable {w : Nat}

/-- **Wrap-around addition**: `[x + y]_w = (x + y) mod 2^w`. -/
theorem toNat_add_wrap (x y : BitVec w) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w :=
  BitVec.toNat_add x y

/-- **Wrap-around subtraction**: `[x − y]_w = (2^w − y + x) mod 2^w`. -/
theorem toNat_sub_wrap (x y : BitVec w) : (x - y).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w :=
  BitVec.toNat_sub x y

/-- Addition that fits does not wrap. -/
theorem toNat_add_of_lt {x y : BitVec w} (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- Subtraction without borrow does not wrap. -/
theorem toNat_sub_of_le {x y : BitVec w} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have e : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The all-ones register holds `2^w − 1`. -/
theorem toNat_allOnes : (BitVec.allOnes w).toNat = 2 ^ w - 1 :=
  BitVec.toNat_allOnes

/-- Truncated subtraction `x ∸ y` on a register: `x − y` if `y ≤ x`, else `0`. -/
def tsub (x y : BitVec w) : BitVec w := if y ≤ x then x - y else 0#w

/-- Halving by a one-bit logical right shift. -/
def halve (x : BitVec w) : BitVec w := x >>> 1

/-- Minimum of two registers by one unsigned comparison. -/
def bmin (x y : BitVec w) : BitVec w := if x ≤ y then x else y

/-- Maximum of two registers by one unsigned comparison. -/
def bmax (x y : BitVec w) : BitVec w := if x ≤ y then y else x

/-- Overflow test for `x + y`, computed without overflowing: `x ≤ (2^w − 1) − y`. -/
abbrev addFits (x y : BitVec w) : Prop := x ≤ BitVec.allOnes w - y

/-- **Truncated subtraction on registers**: `[x ∸ y] = [x] ∸ [y]`. -/
theorem toNat_tsub (x y : BitVec w) : (tsub x y).toNat = x.toNat - y.toNat := by
  unfold tsub
  split
  · rename_i h
    exact toNat_sub_of_le (BitVec.le_def.mp h)
  · rename_i h
    rw [BitVec.le_def] at h
    rw [BitVec.toNat_ofNat, Nat.zero_mod]
    omega

/-- **Halving is a one-bit right shift**: `[x >>> 1] = ⌊[x] / 2⌋`. -/
theorem toNat_halve (x : BitVec w) : (halve x).toNat = x.toNat / 2 := by
  unfold halve
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

/-- Register minimum by one unsigned comparison. -/
theorem toNat_bmin (x y : BitVec w) : (bmin x y).toNat = min x.toNat y.toNat := by
  unfold bmin
  split
  · rename_i h
    rw [BitVec.le_def] at h
    omega
  · rename_i h
    rw [BitVec.le_def] at h
    omega

/-- Register maximum by one unsigned comparison. -/
theorem toNat_bmax (x y : BitVec w) : (bmax x y).toNat = max x.toNat y.toNat := by
  unfold bmax
  split
  · rename_i h
    rw [BitVec.le_def] at h
    omega
  · rename_i h
    rw [BitVec.le_def] at h
    omega

/-- **Overflow test without overflow**: `x ≤ (2^w − 1) − y ↔ [x] + [y] < 2^w`. -/
theorem addFits_iff (x y : BitVec w) : addFits x y ↔ x.toNat + y.toNat < 2 ^ w := by
  have hy := y.isLt
  have hsub : (BitVec.allOnes w - y).toNat = 2 ^ w - 1 - y.toNat := by
    rw [toNat_sub_of_le (by rw [toNat_allOnes]; omega), toNat_allOnes]
  unfold addFits
  rw [BitVec.le_def, hsub]
  -- Each direction separately: `omega` on an `↔` goal would go through `Classical`.
  exact ⟨fun h => by omega, fun h => by omega⟩

end Primitives

section Protocol

variable {w : Nat}

/-- `halfGap` as `ccp.c` computes it: test `2 ≤ x ∧ y ≤ x − 2` (never forming `y + 2`), then
    shift the difference right by one bit. -/
def halfGapBV (x y : BitVec w) : BitVec w :=
  if 2#w ≤ x ∧ y ≤ x - 2#w then halve (x - y) else 0#w

/-- **`halfGap` on registers** equals `halfGap` of the values, for every width. -/
theorem toNat_halfGapBV (x y : BitVec w) : (halfGapBV x y).toNat = halfGap x.toNat y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  unfold halfGapBV halfGap
  rcases Nat.lt_or_ge w 2 with hw | hw
  · -- Registers of width `0` or `1` hold only `0` and `1`: both sides are `0`.
    have hpow : 2 ^ w ≤ 2 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 1 by omega)
      rwa [Nat.pow_one] at this
    rw [if_neg' (show ¬(y.toNat + 2 ≤ x.toNat) by omega)]
    split
    · rw [toNat_halve]
      have := (x - y).isLt
      omega
    · rw [BitVec.toNat_ofNat, Nat.zero_mod]
  · have hpow : 4 ≤ 2 ^ w := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
      rwa [show (2 : Nat) ^ 2 = 4 from rfl] at this
    have h2 : (2#w).toNat = 2 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hc : y.toNat + 2 ≤ x.toNat
    · have c1 : 2#w ≤ x := BitVec.le_def.mpr (by rw [h2]; omega)
      have c2 : y ≤ x - 2#w := BitVec.le_def.mpr (by rw [toNat_sub_of_le (by omega), h2]; omega)
      rw [if_pos' ⟨c1, c2⟩, if_pos' hc, toNat_halve, toNat_sub_of_le (by omega)]
    · have hn : ¬(2#w ≤ x ∧ y ≤ x - 2#w) := by
        intro ⟨c1, c2⟩
        rw [BitVec.le_def, h2] at c1
        rw [BitVec.le_def, toNat_sub_of_le (by rw [h2]; omega), h2] at c2
        omega
      rw [if_neg' hn, if_neg' hc, BitVec.toNat_ofNat, Nat.zero_mod]

/-- Shift amount on registers: `min (x ∸ c) (halfGap x y)`. -/
def shiftAmountBV (c x y : BitVec w) : BitVec w := bmin (tsub x c) (halfGapBV x y)

/-- Shift amount on registers equals the `ℕ` shift amount. -/
theorem toNat_shiftAmountBV (c x y : BitVec w) :
    (shiftAmountBV c x y).toNat = min (x.toNat - c.toNat) (halfGap x.toNat y.toNat) := by
  unfold shiftAmountBV
  rw [toNat_bmin, toNat_tsub, toNat_halfGapBV]

/-- Adding a shift amount to the target register never overflows. -/
theorem shiftAmountBV_add_lt (c x y : BitVec w) : y.toNat + (shiftAmountBV c x y).toNat < 2 ^ w := by
  have hx := x.isLt
  have hy := y.isLt
  rw [toNat_shiftAmountBV]
  unfold halfGap
  split <;> omega

/-- `effectiveTransfer` as `ccp.c` computes it: also capped by the headroom `(2^w − 1) − y`. -/
def effectiveTransferBV (df rf fm : BitVec w) : BitVec w :=
  bmin (shiftAmountBV fm df rf) (BitVec.allOnes w - rf)

/-- The headroom cap of `ccp.c` never binds: the register transfer is the `ℕ` transfer. -/
theorem toNat_effectiveTransferBV (df rf fm : BitVec w) :
    (effectiveTransferBV df rf fm).toNat = min (df.toNat - fm.toNat) (halfGap df.toNat rf.toNat) := by
  have hd := df.isLt
  have hr := rf.isLt
  unfold effectiveTransferBV
  rw [toNat_bmin, toNat_shiftAmountBV, toNat_sub_of_le (by rw [toNat_allOnes]; omega),
    toNat_allOnes]
  exact cap_inactive hd

/-- Recipient update as `ccp.c` computes it: `max fm ((rf + t) ∸ (sh ∸ gm))`. -/
def routeAidBV (df rf sh fm gm : BitVec w) : BitVec w :=
  bmax fm (tsub (rf + effectiveTransferBV df rf fm) (tsub sh gm))

/-- Donor update as `ccp.c` computes it: `df − t`. -/
def routeAidDonorBV (df rf fm : BitVec w) : BitVec w :=
  df - effectiveTransferBV df rf fm

/-- **Recipient update on registers** equals the `ℕ` formula, for every width. -/
theorem toNat_routeAidBV (df rf sh fm gm : BitVec w) :
    (routeAidBV df rf sh fm gm).toNat =
      max fm.toNat (rf.toNat + min (df.toNat - fm.toNat) (halfGap df.toNat rf.toNat) -
        (sh.toNat - gm.toNat)) := by
  have hd := df.isLt
  have hr := rf.isLt
  have ht := toNat_effectiveTransferBV df rf fm
  have hfit : rf.toNat + (effectiveTransferBV df rf fm).toNat < 2 ^ w := by
    rw [ht]
    unfold halfGap
    split <;> omega
  unfold routeAidBV
  rw [toNat_bmax, toNat_tsub, toNat_add_of_lt hfit, toNat_tsub, ht]

/-- **Donor update on registers** equals the `ℕ` formula, for every width. -/
theorem toNat_routeAidDonorBV (df rf fm : BitVec w) :
    (routeAidDonorBV df rf fm).toNat =
      df.toNat - min (df.toNat - fm.toNat) (halfGap df.toNat rf.toNat) := by
  have ht := toNat_effectiveTransferBV df rf fm
  unfold routeAidDonorBV
  rw [toNat_sub_of_le (by rw [ht]; omega), ht]

/-- The admissibility guard as `ccp.c` evaluates it, with overflow-free tests. -/
def guardBV (cf ch id sh bn sn pn fm hm xm gm : BitVec w) : Bool :=
  decide (id ≤ cf ∧ addFits ch sh ∧ addFits bn sn ∧ fm ≤ cf - id ∧
    tsub (ch + sh) gm ≤ hm ∧ tsub (bn + sn) pn ≤ bn ∧ sn ≤ pn ∧ sh ≤ xm)

/-- The register guard equals the `ℕ` guard of `guardToolCallSpec` with limit `2^w`. -/
theorem guardBV_eq (cf ch id sh bn sn pn fm hm xm gm : BitVec w) :
    guardBV cf ch id sh bn sn pn fm hm xm gm =
      decide (id.toNat ≤ cf.toNat ∧ ch.toNat + sh.toNat < 2 ^ w ∧
        bn.toNat + sn.toNat < 2 ^ w ∧ fm.toNat ≤ cf.toNat - id.toNat ∧
        (ch.toNat + sh.toNat) - gm.toNat ≤ hm.toNat ∧ (bn.toNat + sn.toNat) - pn.toNat ≤ bn.toNat ∧
        sn.toNat ≤ pn.toNat ∧ sh.toNat ≤ xm.toNat) := by
  unfold guardBV
  apply decide_eq_decide.mpr
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [BitVec.le_def] at h1 h4 h5 h6 h7 h8
    rw [addFits_iff] at h2 h3
    rw [toNat_sub_of_le h1] at h4
    rw [toNat_tsub, toNat_add_of_lt h2] at h5
    rw [toNat_tsub, toNat_add_of_lt h3] at h6
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨BitVec.le_def.mpr h1, (addFits_iff _ _).mpr h2, (addFits_iff _ _).mpr h3,
      BitVec.le_def.mpr (by rw [toNat_sub_of_le h1]; exact h4),
      BitVec.le_def.mpr (by rw [toNat_tsub, toNat_add_of_lt h2]; exact h5),
      BitVec.le_def.mpr (by rw [toNat_tsub, toNat_add_of_lt h3]; exact h6),
      BitVec.le_def.mpr h7, BitVec.le_def.mpr h8⟩

end Protocol

section Bridges

/-- For 64-bit words the recipient specification is the bit-level program. -/
theorem routeAidSpec_toBitVec_64 (df rf sh fm gm : UInt64) :
    (routeAidSpec df rf sh fm gm).toBitVec =
      routeAidBV df.toBitVec rf.toBitVec sh.toBitVec fm.toBitVec gm.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_routeAidBV]
  exact routeAidSpec_toNat_eq df rf sh fm gm

/-- For 64-bit words the donor specification is the bit-level program. -/
theorem routeAidDonorSpec_toBitVec_64 (df rf fm : UInt64) :
    (routeAidDonorSpec df rf fm).toBitVec =
      routeAidDonorBV df.toBitVec rf.toBitVec fm.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_routeAidDonorBV]
  exact routeAidDonorSpec_toNat_eq df rf fm

/-- For 64-bit words the guard specification is the bit-level program. -/
theorem guardToolCallSpec_eq_guardBV_64 (cf ch id sh bn sn pn fm hm xm gm : UInt64) :
    guardToolCallSpec cf ch id sh bn sn pn fm hm xm gm =
      guardBV cf.toBitVec ch.toBitVec id.toBitVec sh.toBitVec bn.toBitVec sn.toBitVec
        pn.toBitVec fm.toBitVec hm.toBitVec xm.toBitVec gm.toBitVec := by
  rw [guardBV_eq]
  rfl

/-- For 32-bit words the recipient specification is the bit-level program. -/
theorem routeAidSpec_toBitVec_32 (df rf sh fm gm : UInt32) :
    (routeAidSpec df rf sh fm gm).toBitVec =
      routeAidBV df.toBitVec rf.toBitVec sh.toBitVec fm.toBitVec gm.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_routeAidBV]
  exact routeAidSpec_toNat_eq df rf sh fm gm

/-- The C entry point `ccp_route_aid` is the bit-level program at pointer width. -/
theorem ccpRouteAid_toBitVec (df rf sh fm gm : USize) :
    (ccpRouteAid df rf sh fm gm).toBitVec =
      routeAidBV df.toBitVec rf.toBitVec sh.toBitVec fm.toBitVec gm.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_routeAidBV]
  exact routeAidSpec_toNat_eq df rf sh fm gm

/-- The C entry point `ccp_route_aid_donor` is the bit-level program at pointer width. -/
theorem ccpRouteAidDonor_toBitVec (df rf fm : USize) :
    (ccpRouteAidDonor df rf fm).toBitVec = routeAidDonorBV df.toBitVec rf.toBitVec fm.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_routeAidDonorBV]
  exact routeAidDonorSpec_toNat_eq df rf fm

end Bridges

section States

variable {w : Nat} {ι : Type u} [DecidableEq ι]

/-- Bounded shift on a state of `w`-bit registers, using register operations only. -/
def guardedShiftBV (c : BitVec w) (F : ι → BitVec w) (u v : ι) : ι → BitVec w :=
  fun k =>
    if k = u then F u - shiftAmountBV c (F u) (F v)
    else if k = v then F v + shiftAmountBV c (F u) (F v)
    else F k

/-- Apply `guardedShiftBV` along a list of index pairs. -/
def sweepBV (c : BitVec w) : List (ι × ι) → (ι → BitVec w) → (ι → BitVec w)
  | [], F => F
  | (u, v) :: rest, F => sweepBV c rest (guardedShiftBV c F u v)

/-- **No overflow, ever.** A register-level bounded shift, read through `toNat`, is exactly the
    abstract bounded shift — for every state and every width. -/
theorem toNat_guardedShiftBV (c : BitVec w) (F : ι → BitVec w) (u v : ι) :
    (fun k => (guardedShiftBV c F u v k).toNat) =
      guardedShift c.toNat (fun i => (F i).toNat) u v := by
  funext k
  have hd := toNat_shiftAmountBV c (F u) (F v)
  have hfit := shiftAmountBV_add_lt c (F u) (F v)
  have hle : (shiftAmountBV c (F u) (F v)).toNat ≤ (F u).toNat := by rw [hd]; omega
  show (guardedShiftBV c F u v k).toNat = guardedShift c.toNat (fun i => (F i).toNat) u v k
  unfold guardedShiftBV
  by_cases hku : k = u
  · rw [if_pos' hku, hku, guardedShift_source, toNat_sub_of_le hle, hd]
    rfl
  · by_cases hkv : k = v
    · have huv : u ≠ v := fun h => hku (hkv.trans h.symm)
      rw [if_neg' hku, if_pos' hkv, hkv, guardedShift_target _ _ huv, toNat_add_of_lt hfit, hd]
      rfl
    · rw [if_neg' hku, if_neg' hkv, guardedShift_other _ _ u v hku hkv]

/-- A register-level sweep, read through `toNat`, is exactly the abstract sweep. -/
theorem toNat_sweepBV (c : BitVec w) : ∀ (pairs : List (ι × ι)) (F : ι → BitVec w),
    (fun k => (sweepBV c pairs F k).toNat) = sweep c.toNat pairs (fun i => (F i).toNat)
  | [], _ => rfl
  | (u, v) :: rest, F => by
      show (fun k => (sweepBV c rest (guardedShiftBV c F u v) k).toNat) =
        sweep c.toNat rest (guardedShift c.toNat (fun i => (F i).toNat) u v)
      rw [toNat_sweepBV c rest, toNat_guardedShiftBV]

/-- Iterated register-level sweeps, read through `toNat`, are iterated abstract sweeps. -/
theorem toNat_iter_sweepBV (c : BitVec w) (pairs : List (ι × ι)) :
    ∀ (k : Nat) (F : ι → BitVec w),
      (fun i => (iter (sweepBV c pairs) k F i).toNat) =
        iter (sweep c.toNat pairs) k (fun i => (F i).toNat)
  | 0, _ => rfl
  | k + 1, F => by
      show (fun i => (iter (sweepBV c pairs) k (sweepBV c pairs F) i).toNat) =
        iter (sweep c.toNat pairs) k (sweep c.toNat pairs (fun i => (F i).toNat))
      rw [toNat_iter_sweepBV c pairs k, toNat_sweepBV]

/-- Register-level sweeps conserve the total of the register values. -/
theorem sumOver_sweepBV {L : List ι} (hL : L.Nodup) (c : BitVec w) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → BitVec w) :
    sumOver L (fun k => (sweepBV c pairs F k).toNat) = sumOver L (fun k => (F k).toNat) := by
  rw [toNat_sweepBV]
  exact sweep_sumOver hL _ pairs hS _

/-- A register state is fixed by a sweep exactly when every scheduled pair satisfies
    `F u ≤ F v + 1` (as numbers), given registers at or above the floor `c`. -/
theorem sweepBV_eq_self_iff {L : List ι} (hL : L.Nodup) (c : BitVec w) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → BitVec w) (hF : ∀ i, c.toNat ≤ (F i).toNat) :
    sweepBV c pairs F = F ↔ ∀ e ∈ pairs, (F e.1).toNat ≤ (F e.2).toNat + 1 := by
  rw [← sweep_eq_self_iff_balanced hL c.toNat pairs hS (fun i => (F i).toNat) hF,
    ← toNat_sweepBV]
  constructor
  · intro h
    rw [h]
  · intro h
    funext i
    exact BitVec.eq_of_toNat_eq (congrFun h i)

/-- Register-level sweeps stabilise within half the excess potential of the register values. -/
theorem sweepBV_stabilises {L : List ι} (hL : L.Nodup) (c : BitVec w) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → BitVec w) :
    ∃ k, k ≤ excessPotential L (fun i => (F i).toNat) / 2 ∧
      sweepBV c pairs (iter (sweepBV c pairs) k F) = iter (sweepBV c pairs) k F := by
  obtain ⟨k, hk, hfix⟩ := sweep_stabilises_excess hL c.toNat pairs hS (fun i => (F i).toNat)
  refine ⟨k, hk, ?_⟩
  funext i
  apply BitVec.eq_of_toNat_eq
  have h1 : (sweepBV c pairs (iter (sweepBV c pairs) k F) i).toNat =
      sweep c.toNat pairs (fun j => (iter (sweepBV c pairs) k F j).toNat) i :=
    congrFun (toNat_sweepBV c pairs (iter (sweepBV c pairs) k F)) i
  have h2 : (iter (sweepBV c pairs) k F i).toNat =
      iter (sweep c.toNat pairs) k (fun j => (F j).toNat) i :=
    congrFun (toNat_iter_sweepBV c pairs k F) i
  rw [h1, toNat_iter_sweepBV, hfix, ← h2]

end States

section Wrap

variable {w : Nat}

/-- Reading a number into a `w`-bit register: `n ↦ n mod 2^w`. -/
abbrev reg (w n : Nat) : BitVec w := BitVec.ofNat w n

/-- Reading `n` into a `w`-bit register keeps `n mod 2^w`. -/
theorem toNat_reg (n : Nat) : (reg w n).toNat = n % 2 ^ w := BitVec.toNat_ofNat n w

/-- Register reading respects addition (wrap-around). -/
theorem reg_add (a b : Nat) : reg w (a + b) = reg w a + reg w b := BitVec.ofNat_add a b

/-- Register reading respects multiplication (wrap-around). -/
theorem reg_mul (a b : Nat) : reg w (a * b) = reg w a * reg w b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_reg, toNat_reg, toNat_reg, Nat.mul_mod]

/-- Register reading respects subtraction without borrow. -/
theorem reg_sub {a c : Nat} (h : c ≤ a) : reg w (a - c) = reg w a - reg w c := by
  have e : reg w a = reg w (a - c) + reg w c := by rw [← reg_add, Nat.sub_add_cancel h]
  rw [e, BitVec.add_sub_cancel]

/-- Reading a register's value back gives the register. -/
theorem reg_toNat (x : BitVec w) : reg w x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_reg, Nat.mod_eq_of_lt x.isLt]

/-- **Quadratic shift identity in registers**: with the hypotheses of `sq_shift_identity`,
    `(x−d)² + (y+d)² + 2d(x−y−2d) + 2d² = x² + y²` holds in `w`-bit arithmetic, even if the
    squares overflow. -/
theorem sq_shift_identity_reg (x y d : BitVec w) (hyx : y.toNat ≤ x.toNat)
    (h : 2 * d.toNat ≤ x.toNat - y.toNat) :
    (x - d) * (x - d) + (y + d) * (y + d) + 2#w * d * (x - y - 2#w * d) + 2#w * d * d =
      x * x + y * y := by
  have e := congrArg (reg w) (sq_shift_identity x.toNat y.toNat d.toNat h)
  have hdx : d.toNat ≤ x.toNat := by omega
  simp only [reg_add, reg_mul, reg_sub hdx, reg_sub h, reg_sub hyx, reg_toNat] at e
  exact e

/-- **Bracket identity in registers**: if `x ∈ {q, q+1}` then `(2q+1)·x = x² + q(q+1)` in
    `w`-bit arithmetic. -/
theorem bracket_eq_reg (q x : BitVec w) (h : x.toNat = q.toNat ∨ x.toNat = q.toNat + 1) :
    (2#w * q + 1#w) * x = x * x + q * (q + 1#w) := by
  have e := congrArg (reg w) (bracket_eq q.toNat x.toNat h)
  simp only [reg_add, reg_mul, reg_toNat] at e
  exact e

/-- The gap `|x − y|` on registers: compare, then subtract the smaller from the larger. -/
def gapBV (x y : BitVec w) : BitVec w := if y ≤ x then x - y else y - x

/-- The register gap is the `ℕ` gap `|x − y|`. -/
theorem toNat_gapBV (x y : BitVec w) : (gapBV x y).toNat = gap x.toNat y.toNat := by
  unfold gapBV gap
  split
  · rename_i h
    rw [BitVec.le_def] at h
    rw [toNat_sub_of_le h]
    omega
  · rename_i h
    rw [BitVec.le_def] at h
    rw [toNat_sub_of_le (by omega)]
    omega

/-- Reading the `ℕ` gap into a register gives the register gap. -/
theorem reg_gap (x y : BitVec w) : reg w (gap x.toNat y.toNat) = gapBV x y := by
  rw [← toNat_gapBV, reg_toNat]

/-- **Parallelogram law in registers**: `2(x+y)² + 2|x−y|² = (2x)² + (2y)²` in `w`-bit
    arithmetic, for all registers. -/
theorem parallelogram_reg (x y : BitVec w) :
    (x + y) * (x + y) + (x + y) * (x + y) + 2#w * (gapBV x y * gapBV x y) =
      2#w * x * (2#w * x) + 2#w * y * (2#w * y) := by
  have e := congrArg (reg w) (parallelogram x.toNat y.toNat)
  simp only [reg_add, reg_mul, reg_gap, reg_toNat] at e
  exact e

/-- **Pair total in registers**: donor and recipient updates add up to `df + rf` (as a
    wrap-around register sum), whenever the recipient is at the floor or above and the shock is
    absorbed. -/
theorem pair_total_reg (df rf sh fm gm : BitVec w) (hr : fm.toNat ≤ rf.toNat)
    (hs : sh.toNat ≤ gm.toNat) :
    routeAidDonorBV df rf fm + routeAidBV df rf sh fm gm = df + rf := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_routeAidDonorBV, toNat_routeAidBV,
    pair_total_preserved df.toNat rf.toNat fm.toNat sh.toNat gm.toNat hr hs]

variable {ι : Type u}

/-- A machine checksum: the wrap-around sum of the registers listed in `L`. -/
def regSum (L : List ι) (F : ι → BitVec w) : BitVec w := (L.map F).foldl (· + ·) 0#w

private theorem foldl_reg (F : ι → BitVec w) : ∀ (L : List ι) (acc : BitVec w) (a : Nat),
    acc = reg w a →
      (L.map F).foldl (· + ·) acc = reg w ((L.map (fun i => (F i).toNat)).foldl (· + ·) a)
  | [], _, _, h => h
  | i :: L, acc, a, h => by
      show (L.map F).foldl (· + ·) (acc + F i) =
        reg w ((L.map (fun i => (F i).toNat)).foldl (· + ·) (a + (F i).toNat))
      exact foldl_reg F L _ _ (by rw [reg_add, reg_toNat, h])

/-- The checksum is the total of the register values, reduced modulo `2^w`. -/
theorem regSum_eq_reg (L : List ι) (F : ι → BitVec w) :
    regSum L F = reg w (sumOver L (fun i => (F i).toNat)) :=
  foldl_reg F L 0#w 0 rfl

/-- **The checksum is conserved** by register-level sweeps. -/
theorem regSum_sweepBV [DecidableEq ι] {L : List ι} (hL : L.Nodup) (c : BitVec w) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → BitVec w) :
    regSum L (sweepBV c pairs F) = regSum L F := by
  rw [regSum_eq_reg, regSum_eq_reg, sumOver_sweepBV hL c pairs hS F]

end Wrap

end CosmicCovenant.Machine
