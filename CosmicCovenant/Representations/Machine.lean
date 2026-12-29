import CosmicCovenant.Protocol.FFI
import CosmicCovenant.Abstract.Sweep
import CosmicCovenant.Representations.Columns

/-!
# Machine arithmetic on `w`-bit registers

The arithmetic of `c/ccp.c`, transcribed by hand into Lean functions on `BitVec w`: truncated
subtraction, minimum, maximum, the half gap (halving is a one-bit right shift here and `/ 2` in C),
the two pair updates and the guard. For every width `w`, each of them gives the value of its `ℕ`
formula.

Lean does not read the C file. `difftest` compares the compiled C with the `ℕ` specifications on
sampled inputs. CBMC compares the C text, for all 64-bit inputs, with a copy of the specifications
written by hand in C, and checks that no `+` or `-` in it wraps around. The theorems below are about
results, not about the steps in between.

* **Machine words.** For every type of machine word the specifications `routeAidSpec`,
  `routeAidDonorSpec` and `guardToolCallSpec`, read as bits, are these register programs. `BitVec w`
  is made a machine word here, so the results of `Protocol.FFI` hold for registers of any width.
* **States.** `guardedShiftBV` and `sweepBV` move units between the registers of a state. Read as
  numbers they are `guardedShift` and `sweep`, for every state. They are not the pair updates run in
  a loop: `routeAidBV` also lifts a recipient that is below the floor up to it, which adds units.
  Registers holding `12` and `0`, with floor `10`, become `10` and `2` under `sweepBV` but `10` and
  `10` under the pair updates. If every register starts at or above the floor, the two agree
  (`toBits_routeSweep`).
* **Equations.** Registers with `+`, `−`, `×` are the integers modulo `2^w`, so polynomial
  identities hold for all registers, whether or not anything overflows (`sq_shift_identity_reg`,
  `parallelogram_reg`).
* **Checksum.** The wrap-around sum of a list of registers is unchanged by a sweep. It is unchanged
  by every move between two of them, whatever the amount (`regSum_move`), so it is no sign that a
  sweep moved the right amounts.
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

/-- The half gap with the test of `half_gap` in `ccp.c`: if `2 ≤ x ∧ y ≤ x − 2` (never forming
    `y + 2`), shift the difference right by one bit; otherwise `0`. -/
def halfGapBV (x y : BitVec w) : BitVec w :=
  if 2#w ≤ x ∧ y ≤ x - 2#w then halve (x - y) else 0#w

/-- The test in `halfGapBV` can be left out: it is a truncated subtraction and a shift. -/
theorem halfGapBV_eq (x y : BitVec w) : halfGapBV x y = halve (tsub x y) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  unfold halfGapBV
  rw [toNat_halve, toNat_tsub]
  rcases Nat.lt_or_ge w 2 with hw | hw
  · -- A register of width `0` or `1` holds `0` or `1`, and `2#w` has wrapped to `0`.
    have hpow : 2 ^ w ≤ 2 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 1 by omega)
      rwa [Nat.pow_one] at this
    split
    · rw [toNat_halve]
      have := (x - y).isLt
      omega
    · rw [BitVec.toNat_ofNat, Nat.zero_mod]
      omega
  · have hpow : 4 ≤ 2 ^ w := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
      rwa [show (2 : Nat) ^ 2 = 4 from rfl] at this
    have h2 : (2#w).toNat = 2 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hc : y.toNat + 2 ≤ x.toNat
    · have c1 : 2#w ≤ x := BitVec.le_def.mpr (by rw [h2]; omega)
      have c2 : y ≤ x - 2#w := BitVec.le_def.mpr (by rw [toNat_sub_of_le (by omega), h2]; omega)
      rw [if_pos' ⟨c1, c2⟩, toNat_halve, toNat_sub_of_le (by omega)]
    · have hn : ¬(2#w ≤ x ∧ y ≤ x - 2#w) := by
        intro ⟨c1, c2⟩
        rw [BitVec.le_def, h2] at c1
        rw [BitVec.le_def, toNat_sub_of_le (by rw [h2]; omega), h2] at c2
        omega
      rw [if_neg' hn, BitVec.toNat_ofNat, Nat.zero_mod]
      omega

/-- **The half gap on registers** holds the half gap of the values, for every width. -/
theorem toNat_halfGapBV (x y : BitVec w) : (halfGapBV x y).toNat = halfGap x.toNat y.toNat := by
  rw [halfGapBV_eq, toNat_halve, toNat_tsub, halfGap_eq]

/-- Shift amount on registers: `min (x ∸ c) (halfGap x y)`. -/
def shiftAmountBV (c x y : BitVec w) : BitVec w := bmin (tsub x c) (halfGapBV x y)

/-- The shift amount on registers holds the `ℕ` shift amount. -/
theorem toNat_shiftAmountBV (c x y : BitVec w) :
    (shiftAmountBV c x y).toNat = min (x.toNat - c.toNat) (halfGap x.toNat y.toNat) := by
  unfold shiftAmountBV
  rw [toNat_bmin, toNat_tsub, toNat_halfGapBV]

/-- Adding a shift amount to the target register never overflows. -/
theorem shiftAmountBV_add_lt (c x y : BitVec w) : y.toNat + (shiftAmountBV c x y).toNat < 2 ^ w := by
  have hx := x.isLt
  have hy := y.isLt
  rw [toNat_shiftAmountBV, halfGap_eq]
  omega

/-- The shift amount, capped also by the headroom `(2^w − 1) − rf` of the recipient, as
    `effective_transfer` in `ccp.c` caps it. -/
def effectiveTransferBV (df rf fm : BitVec w) : BitVec w :=
  bmin (shiftAmountBV fm df rf) (BitVec.allOnes w - rf)

/-- The headroom cap never binds: the capped amount holds the `ℕ` shift amount. -/
theorem toNat_effectiveTransferBV (df rf fm : BitVec w) :
    (effectiveTransferBV df rf fm).toNat = min (df.toNat - fm.toNat) (halfGap df.toNat rf.toNat) := by
  have hd := df.isLt
  have hr := rf.isLt
  unfold effectiveTransferBV
  rw [toNat_bmin, toNat_shiftAmountBV, toNat_sub_of_le (by rw [toNat_allOnes]; omega),
    toNat_allOnes]
  exact cap_inactive hd

/-- Recipient update `max fm ((rf + t) ∸ (sh ∸ gm))` on registers. -/
def routeAidBV (df rf sh fm gm : BitVec w) : BitVec w :=
  bmax fm (tsub (rf + effectiveTransferBV df rf fm) (tsub sh gm))

/-- Donor update `df − t` on registers. -/
def routeAidDonorBV (df rf fm : BitVec w) : BitVec w :=
  df - effectiveTransferBV df rf fm

/-- **The recipient update on registers** holds the value of the `ℕ` formula, for every width. -/
theorem toNat_routeAidBV (df rf sh fm gm : BitVec w) :
    (routeAidBV df rf sh fm gm).toNat =
      max fm.toNat (rf.toNat + min (df.toNat - fm.toNat) (halfGap df.toNat rf.toNat) -
        (sh.toNat - gm.toNat)) := by
  have hd := df.isLt
  have hr := rf.isLt
  have ht := toNat_effectiveTransferBV df rf fm
  have hfit : rf.toNat + (effectiveTransferBV df rf fm).toNat < 2 ^ w := by
    rw [ht, halfGap_eq]
    omega
  unfold routeAidBV
  rw [toNat_bmax, toNat_tsub, toNat_add_of_lt hfit, toNat_tsub, ht]

/-- **The donor update on registers** holds the value of the `ℕ` formula, for every width. -/
theorem toNat_routeAidDonorBV (df rf fm : BitVec w) :
    (routeAidDonorBV df rf fm).toNat =
      df.toNat - min (df.toNat - fm.toNat) (halfGap df.toNat rf.toNat) := by
  have ht := toNat_effectiveTransferBV df rf fm
  unfold routeAidDonorBV
  rw [toNat_sub_of_le (by rw [ht]; omega), ht]

/-- The guard on registers, with overflow tested by `addFits`. When such a test fails the sum has
    wrapped, and the answer is `false` whatever the later tests make of it. -/
def guardBV (cf ch id sh bn sn pn fm hm xm gm : BitVec w) : Bool :=
  decide (id ≤ cf ∧ addFits ch sh ∧ addFits bn sn ∧ fm ≤ cf - id ∧
    tsub (ch + sh) gm ≤ hm ∧ tsub (bn + sn) pn ≤ bn ∧ sn ≤ pn ∧ sh ≤ xm)

/-- **The guard on registers** gives the answer of the `ℕ` guard with limit `2^w`, for every
    width. -/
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

section Words

/-- Registers of any width are machine words. -/
instance (w : Nat) : MachineWord (BitVec w) where
  bits          := w
  toNat         := BitVec.toNat
  ofNat         := BitVec.ofNat w
  toNat_lt x    := x.isLt
  toNat_ofNat n := BitVec.toNat_ofNat n w
  ofNat_toNat x := BitVec.eq_of_toNat_eq (by
    show (BitVec.ofNat w x.toNat).toNat = x.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

variable {W : Type} [MachineWord W]

/-- The bits of a machine word. For `UInt64`, `UInt32` and `USize` this is `toBitVec`, and for
    `BitVec w` it is the register itself. -/
def toBits (x : W) : BitVec (MachineWord.bits (W := W)) :=
  ⟨⟨MachineWord.toNat x, MachineWord.toNat_lt x⟩⟩

/-- **Recipient update.** For every type of machine word, the bits of `routeAidSpec` are
    `routeAidBV` of the bits. -/
theorem toBits_routeAidSpec (df rf sh fm gm : W) :
    toBits (routeAidSpec df rf sh fm gm) =
      routeAidBV (toBits df) (toBits rf) (toBits sh) (toBits fm) (toBits gm) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_routeAidBV]
  exact routeAidSpec_toNat_eq df rf sh fm gm

/-- **Donor update.** For every type of machine word, the bits of `routeAidDonorSpec` are
    `routeAidDonorBV` of the bits. -/
theorem toBits_routeAidDonorSpec (df rf fm : W) :
    toBits (routeAidDonorSpec df rf fm) = routeAidDonorBV (toBits df) (toBits rf) (toBits fm) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_routeAidDonorBV]
  exact routeAidDonorSpec_toNat_eq df rf fm

/-- **Guard.** For every type of machine word, `guardToolCallSpec` is `guardBV` of the bits. -/
theorem guardToolCallSpec_eq_guardBV (cf ch id sh bn sn pn fm hm xm gm : W) :
    guardToolCallSpec cf ch id sh bn sn pn fm hm xm gm =
      guardBV (toBits cf) (toBits ch) (toBits id) (toBits sh) (toBits bn) (toBits sn) (toBits pn)
        (toBits fm) (toBits hm) (toBits xm) (toBits gm) := by
  rw [guardBV_eq]
  rfl

/-- `ccpRouteAid`, the Lean definition attached to the C symbol `ccp_route_aid`, is the register
    program at pointer width. This says nothing about the C function. -/
theorem ccpRouteAid_toBitVec (df rf sh fm gm : USize) :
    (ccpRouteAid df rf sh fm gm).toBitVec =
      routeAidBV df.toBitVec rf.toBitVec sh.toBitVec fm.toBitVec gm.toBitVec :=
  toBits_routeAidSpec df rf sh fm gm

/-- `ccpRouteAidDonor`, the Lean definition attached to the C symbol `ccp_route_aid_donor`, is the
    register program at pointer width. This says nothing about the C function. -/
theorem ccpRouteAidDonor_toBitVec (df rf fm : USize) :
    (ccpRouteAidDonor df rf fm).toBitVec = routeAidDonorBV df.toBitVec rf.toBitVec fm.toBitVec :=
  toBits_routeAidDonorSpec df rf fm

/-- `ccpGuardToolCall`, the Lean definition attached to the C symbol `ccp_guard_tool_call`, is the
    register program at pointer width. This says nothing about the C function. -/
theorem ccpGuardToolCall_eq_guardBV (cf ch id sh bn sn pn fm hm xm gm : USize) :
    ccpGuardToolCall cf ch id sh bn sn pn fm hm xm gm =
      guardBV cf.toBitVec ch.toBitVec id.toBitVec sh.toBitVec bn.toBitVec sn.toBitVec pn.toBitVec
        fm.toBitVec hm.toBitVec xm.toBitVec gm.toBitVec :=
  guardToolCallSpec_eq_guardBV cf ch id sh bn sn pn fm hm xm gm

end Words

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

/-- **One move on registers**, read as numbers, is the bounded shift of the numbers: for every
    state and every width. -/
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

/-- **A sweep on registers**, read as numbers, is the sweep of the numbers: for every schedule,
    every state and every width. -/
theorem toNat_sweepBV (c : BitVec w) : ∀ (pairs : List (ι × ι)) (F : ι → BitVec w),
    (fun k => (sweepBV c pairs F k).toNat) = sweep c.toNat pairs (fun i => (F i).toNat)
  | [], _ => rfl
  | (u, v) :: rest, F => by
      show (fun k => (sweepBV c rest (guardedShiftBV c F u v) k).toNat) =
        sweep c.toNat rest (guardedShift c.toNat (fun i => (F i).toNat) u v)
      rw [toNat_sweepBV c rest, toNat_guardedShiftBV]

/-- Iterated register sweeps, read as numbers, are iterated sweeps. -/
theorem toNat_iter_sweepBV (c : BitVec w) (pairs : List (ι × ι)) :
    ∀ (k : Nat) (F : ι → BitVec w),
      (fun i => (iter (sweepBV c pairs) k F i).toNat) =
        iter (sweep c.toNat pairs) k (fun i => (F i).toNat)
  | 0, _ => rfl
  | k + 1, F => by
      show (fun i => (iter (sweepBV c pairs) k (sweepBV c pairs F) i).toNat) =
        iter (sweep c.toNat pairs) k (sweep c.toNat pairs (fun i => (F i).toNat))
      rw [toNat_iter_sweepBV c pairs k, toNat_sweepBV]

/-- **The two pair updates in a loop.** For every type of machine word, `routeSweep` read as bits is
    `sweepBV`, provided every register starts at or above the floor. Below it they can differ. -/
theorem toBits_routeSweep {W : Type} [MachineWord W] (f_min : W) (pairs : List (ι × ι)) (F : ι → W)
    (hF : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i)) :
    (fun i => toBits (routeSweep f_min pairs F i)) =
      sweepBV (toBits f_min) pairs (fun i => toBits (F i)) := by
  funext i
  apply BitVec.eq_of_toNat_eq
  exact (congrFun (routeSweep_toNat f_min pairs F hF) i).trans
    (congrFun (toNat_sweepBV (toBits f_min) pairs (fun i => toBits (F i))) i).symm

/-- Register sweeps conserve the total of the register values. -/
theorem sumOver_sweepBV {L : List ι} (hL : L.Nodup) (c : BitVec w) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → BitVec w) :
    sumOver L (fun k => (sweepBV c pairs F k).toNat) = sumOver L (fun k => (F k).toNat) := by
  rw [toNat_sweepBV]
  exact sweep_sumOver hL _ pairs hS _

/-- **Fixed register states.** A sweep changes nothing exactly when, for every scheduled pair
    `(u, v)`, register `u` is at or below the floor or at most one above register `v`. -/
theorem sweepBV_eq_self_iff (c : BitVec w) (pairs : List (ι × ι)) (F : ι → BitVec w) :
    sweepBV c pairs F = F ↔
      ∀ e ∈ pairs, (F e.1).toNat ≤ c.toNat ∨ (F e.1).toNat ≤ (F e.2).toNat + 1 := by
  rw [← sweep_eq_self_iff_stuck_or_close c.toNat pairs (fun i => (F i).toNat),
    ← toNat_sweepBV]
  constructor
  · intro h
    rw [h]
  · intro h
    funext i
    exact BitVec.eq_of_toNat_eq (congrFun h i)

/-- **Register sweeps settle, and stay settled.** With `E` the excess potential of the register
    values, every sweep after the first `E / 2` changes nothing. -/
theorem sweepBV_stabilises {L : List ι} (hL : L.Nodup) (c : BitVec w) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → BitVec w) {k : Nat}
    (hk : excessPotential L (fun i => (F i).toNat) / 2 ≤ k) :
    sweepBV c pairs (iter (sweepBV c pairs) k F) = iter (sweepBV c pairs) k F := by
  have hfix := sweep_settled_from hL c.toNat pairs hS (fun i => (F i).toNat) hk
  funext i
  apply BitVec.eq_of_toNat_eq
  have h1 : (sweepBV c pairs (iter (sweepBV c pairs) k F) i).toNat =
      sweep c.toNat pairs (fun i => (iter (sweepBV c pairs) k F i).toNat) i :=
    congrFun (toNat_sweepBV c pairs (iter (sweepBV c pairs) k F)) i
  have h2 : (iter (sweepBV c pairs) k F i).toNat =
      iter (sweep c.toNat pairs) k (fun i => (F i).toNat) i :=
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

private theorem reg_eq_of_add_mul {a b c : Nat} (h : a + 2 ^ w * c = b) : reg w a = reg w b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_reg, toNat_reg, ← h, Nat.add_mul_mod_self_left]

/-- In base 2, `w` columns of addition compute the register sum of the two numbers. -/
theorem reg_addColumns {xs ys : List Nat} (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    reg w (Columns.valueLE 2 (Columns.addColumns 2 w 0 xs ys).1) =
      reg w (Columns.valueLE 2 xs) + reg w (Columns.valueLE 2 ys) := by
  have h := Columns.addColumns_spec 2 w 0 xs ys hx hy
  rw [Nat.zero_add] at h
  rw [reg_eq_of_add_mul h, reg_add]

/-- In base 2, `w` columns of subtraction compute the register difference of the two numbers. -/
theorem reg_subColumns {xs ys : List Nat} (hx : xs.length ≤ w) (hy : ys.length ≤ w)
    (vy : Columns.Valid 2 ys) :
    reg w (Columns.valueLE 2 (Columns.subColumns 2 w 0 xs ys).1) =
      reg w (Columns.valueLE 2 xs) - reg w (Columns.valueLE 2 ys) := by
  have h := Columns.subColumns_spec 2 (by decide) w 0 xs ys hx hy vy (by decide)
  rw [Nat.add_zero] at h
  rw [reg_eq_of_add_mul h.symm, reg_add, BitVec.add_sub_cancel]

-- A register is `reg w X` for numbers `X` as large as we like. An identity of `ℕ` that needs its
-- subtractions not to truncate therefore holds for all registers.
private theorem exists_large_reg (x : BitVec w) : ∃ X, reg w X = x ∧ 3 * 2 ^ w ≤ X :=
  ⟨x.toNat + 2 ^ w * 3, (reg_eq_of_add_mul rfl).symm.trans (reg_toNat x), by omega⟩

/-- **Shift identity in registers**: `(x − d)² + (y + d)² + 2d(x − y − 2d) + 2d² = x² + y²`, for all
    registers. -/
theorem sq_shift_identity_reg (x y d : BitVec w) :
    (x - d) * (x - d) + (y + d) * (y + d) + 2#w * d * (x - y - 2#w * d) + 2#w * d * d =
      x * x + y * y := by
  obtain ⟨X, hX, hge⟩ := exists_large_reg x
  have hy := y.isLt
  have hd := d.isLt
  have h : 2 * d.toNat ≤ X - y.toNat := by omega
  have e := congrArg (reg w) (sq_shift_identity X y.toNat d.toNat h)
  simp only [reg_add, reg_mul, reg_sub (show d.toNat ≤ X by omega), reg_sub h,
    reg_sub (show y.toNat ≤ X by omega), reg_toNat, hX] at e
  exact e

/-- **Bracket identity in registers**: `(2q + 1)x = x² + q(q + 1)` if `x` is `q` or `q + 1`. -/
theorem bracket_eq_reg (q x : BitVec w) (h : x = q ∨ x = q + 1#w) :
    (2#w * q + 1#w) * x = x * x + q * (q + 1#w) := by
  have key : ∀ X, X = q.toNat ∨ X = q.toNat + 1 →
      (2#w * q + 1#w) * reg w X = reg w X * reg w X + q * (q + 1#w) := by
    intro X hX
    have e := congrArg (reg w) (bracket_eq q.toNat X hX)
    simp only [reg_add, reg_mul, reg_toNat] at e
    exact e
  rcases h with rfl | rfl
  · have e := key x.toNat (Or.inl rfl)
    rwa [reg_toNat] at e
  · have e := key (q.toNat + 1) (Or.inr rfl)
    rwa [reg_add, reg_toNat] at e

/-- **Parallelogram law in registers**: `(x + y)² + (x − y)² = 2x² + 2y²`, for all registers. -/
theorem parallelogram_reg (x y : BitVec w) :
    (x + y) * (x + y) + (x - y) * (x - y) = 2#w * (x * x) + 2#w * (y * y) := by
  obtain ⟨X, hX, hge⟩ := exists_large_reg x
  have hy := y.isLt
  have nat : ∀ Y T : Nat, (Y + T + Y) * (Y + T + Y) + T * T =
      2 * ((Y + T) * (Y + T)) + 2 * (Y * Y) := by
    intro Y T
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]
    simp only [Nat.mul_comm T Y]
    omega
  have n := nat y.toNat (X - y.toNat)
  rw [show y.toNat + (X - y.toNat) = X by omega] at n
  have e := congrArg (reg w) n
  simp only [reg_add, reg_mul, reg_sub (show y.toNat ≤ X by omega), reg_toNat, hX] at e
  exact e

/-- **Pair total in registers**: the donor and recipient updates add up to `df + rf` as a
    wrap-around sum, if the recipient starts at or above the floor and the buffer absorbs the
    shock. -/
theorem pair_total_reg (df rf sh fm gm : BitVec w) (hr : fm.toNat ≤ rf.toNat)
    (hs : sh.toNat ≤ gm.toNat) :
    routeAidDonorBV df rf fm + routeAidBV df rf sh fm gm = df + rf := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_routeAidDonorBV, toNat_routeAidBV,
    pair_total_preserved df.toNat rf.toNat fm.toNat sh.toNat gm.toNat hr hs]

variable {ι : Type u}

/-- A checksum: the wrap-around sum of the registers listed in `L`. -/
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

private theorem regSum_eq_of_move {L : List ι} [DecidableEq ι] (hL : L.Nodup)
    {F G : ι → BitVec w} {u v : ι} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (t : BitVec w)
    (gu : G u = F u - t) (gv : G v = F v + t) (hG : ∀ k, k ≠ u → k ≠ v → G k = F k) :
    regSum L G = regSum L F := by
  have h := sumOver_update_two hL hu hv huv (f := fun i => (F i).toNat) (g := fun i => (G i).toNat)
    (fun k hku hkv => congrArg BitVec.toNat (hG k hku hkv))
  have e := congrArg (reg w) h
  simp only [reg_add, reg_toNat, gu, gv] at e
  have pair : F u - t + (F v + t) = F u + F v := by
    rw [BitVec.add_comm (F v) t, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [pair] at e
  have e' := congrArg (fun z => z - (F u + F v)) e
  simp only [BitVec.add_sub_cancel] at e'
  rw [regSum_eq_reg, regSum_eq_reg, e']

/-- **What the checksum does not show.** It is unchanged by moving any amount `t` between two listed
    registers, even one that overdraws the first or overflows the second. -/
theorem regSum_move [DecidableEq ι] {L : List ι} (hL : L.Nodup) (F : ι → BitVec w) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (t : BitVec w) :
    regSum L (fun k => if k = u then F u - t else if k = v then F v + t else F k) = regSum L F :=
  regSum_eq_of_move hL hu hv huv t (if_pos' rfl)
    ((if_neg' (fun h : v = u => huv h.symm)).trans (if_pos' rfl))
    (fun _ hku hkv => (if_neg' hku).trans (if_neg' hkv))

/-- **The checksum is unchanged by register sweeps.** -/
theorem regSum_sweepBV [DecidableEq ι] {L : List ι} (hL : L.Nodup) (c : BitVec w) (pairs : List (ι × ι))
    (hS : Supported L pairs) (F : ι → BitVec w) :
    regSum L (sweepBV c pairs F) = regSum L F := by
  rw [regSum_eq_reg, regSum_eq_reg, sumOver_sweepBV hL c pairs hS F]

end Wrap

end CosmicCovenant.Machine
