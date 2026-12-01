import CosmicCovenant.Abstract.Schedules
import CosmicCovenant.Applications.Design

/-!
# Covenant Relay: verified store-and-forward messaging (Part V)

A message is created with a budget of `L` copies. When a radio holding `x` copies meets a radio
holding `y` copies of the same message, it hands over `min (x ∸ 1, halfGap x y)` copies: the
library's guarded move with floor `1`. Against a radio with no copy this is exactly *binary
spray-and-wait* (hand over `⌊x/2⌋`, keep `⌈x/2⌉`).

* **Bounded load** — the copy count never exceeds `L`, in any order of encounters.
* **No loss** — a radio that holds a copy keeps at least one.
* **Bounded hand-offs** — in any order, at most `⌊E₀/2⌋` encounters move copies, where
  `E₀ = L² − ⌊L²/n⌋` for a message starting at one radio.
* **Sequence numbers** — `w`-bit wrap-around sequence numbers compare correctly while fewer than
  `2^(w−1)` messages separate them (serial-number arithmetic), and the comparison is asymmetric.
-/

namespace CosmicCovenant.Relay

open CosmicCovenant CosmicCovenant.Abstract

universe u

variable {ι : Type u} [DecidableEq ι]

/-- One encounter: radio `u` offers copies of a message to radio `v` (guarded move, floor 1). -/
def encounter (f : ι → Nat) (u v : ι) : ι → Nat := guardedShift 1 f u v

/-- A sequence of encounters, in the order they happen. -/
def encounters (es : List (ι × ι)) (f : ι → Nat) : ι → Nat := sweep 1 es f

/-- **Binary spray-and-wait**: a radio with `x ≥ 2` copies meeting a radio with none hands over
    `⌊x/2⌋` and keeps `x − ⌊x/2⌋`. -/
theorem encounter_binary_spray (f : ι → Nat) {u v : ι} (huv : u ≠ v) (h0 : f v = 0)
    (h2 : 2 ≤ f u) :
    encounter f u v u = f u - f u / 2 ∧ encounter f u v v = f u / 2 := by
  have ht : shiftAmount 1 f u v = f u / 2 := by
    unfold shiftAmount halfGap
    rw [h0, if_pos' (show 0 + 2 ≤ f u by omega)]
    omega
  unfold encounter
  rw [guardedShift_source, guardedShift_target 1 f huv, ht, h0]
  exact ⟨rfl, Nat.zero_add _⟩

omit [DecidableEq ι] in
/-- A radio with one copy keeps it: it waits for the destination. -/
theorem encounter_wait (f : ι → Nat) (u v : ι) (h1 : f u = 1) : shiftAmount 1 f u v = 0 := by
  have := shiftAmount_le_surplus 1 f u v
  omega

/-- **Bounded load**: encounters never create or destroy copies. -/
theorem copies_conserved {L : List ι} (hL : L.Nodup) (es : List (ι × ι)) (hS : Supported L es)
    (f : ι → Nat) : sumOver L (encounters es f) = sumOver L f :=
  sweep_sumOver hL 1 es hS f

/-- One encounter never takes a radio's last copy. -/
theorem holder_stays (f : ι → Nat) (u v : ι) (i : ι) (h : 1 ≤ f i) : 1 ≤ encounter f u v i := by
  unfold encounter
  by_cases hiu : i = u
  · subst hiu
    rw [guardedShift_source]
    have := shiftAmount_le_surplus 1 f i v
    omega
  · by_cases hiv : i = v
    · subst hiv
      rw [guardedShift_target 1 f (Ne.symm hiu)]
      omega
    · rw [guardedShift_other 1 f u v hiu hiv]
      exact h

/-- **No loss**: whatever the order of encounters, a radio that holds a copy keeps one. -/
theorem holders_keep_copies : ∀ (es : List (ι × ι)) (f : ι → Nat) (i : ι), 1 ≤ f i →
    1 ≤ encounters es f i
  | [], _, _, h => h
  | (u, v) :: rest, f, i, h =>
      holders_keep_copies rest (guardedShift 1 f u v) i (holder_stays f u v i h)

theorem indicator_sq (i : ι) (c : Nat) :
    (fun k => indicator i c k * indicator i c k) = indicator i (c * c) := by
  funext k
  unfold indicator
  by_cases hk : k = i
  · rw [if_pos' hk, if_pos' hk]
  · rw [if_neg' hk, if_neg' hk]

/-- The excess of a fresh message: `L` copies at one of `n` radios gives `E₀ = L² − ⌊L²/n⌋`. -/
theorem excess_fresh {L : List ι} (hL : L.Nodup) {src : ι} (hs : src ∈ L) (copies : Nat) :
    excessPotential L (indicator src copies) =
      copies * copies - copies * copies / L.length := by
  unfold excessPotential sqSumOver
  rw [indicator_sq, sumOver_indicator hL hs, sumOver_indicator hL hs]

/-- **Bounded hand-offs**: in ANY order of encounters, at most `⌊(L² − ⌊L²/n⌋)/2⌋` of them move
    copies of a message that started with `L` copies at one radio. -/
theorem handoffs_le {L : List ι} (hL : L.Nodup) (s : Nat → ι × ι) (hs : RunSupported L s)
    {src : ι} (hsrc : src ∈ L) (copies t : Nat) :
    productiveCount 1 s (indicator src copies) t ≤
      (copies * copies - copies * copies / L.length) / 2 := by
  rw [← excess_fresh hL hsrc copies]
  exact productiveCount_le hL 1 s hs _ t

/-! ## Sequence numbers (serial-number arithmetic) -/

section Seq

variable {w : Nat}

/-- `x` precedes `y` on the `w`-bit sequence circle: they differ, and `y − x` (mod `2^w`) is
    less than half the circle. -/
def seqLt (x y : BitVec w) : Prop := x ≠ y ∧ (y - x).toNat < 2 ^ (w - 1)

instance (x y : BitVec w) : Decidable (seqLt x y) := by
  unfold seqLt
  exact inferInstance

private theorem half_add_half (hw : 1 ≤ w) : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
  cases w with
  | zero => exact absurd hw (by decide)
  | succ k =>
      rw [Nat.add_sub_cancel, Nat.pow_succ]
      omega

/-- **Wrap-around sequence numbers compare correctly**: if counter `a` is older than `b` by fewer
    than `2^(w−1)` steps, their `w`-bit registers satisfy `seqLt`, even across wrap-around. -/
theorem seqLt_of_lt {a b : Nat} (hab : a < b) (hgap : b - a < 2 ^ (w - 1)) :
    seqLt (Machine.reg w a) (Machine.reg w b) := by
  have hlt : b - a < 2 ^ w :=
    Nat.lt_of_lt_of_le hgap (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1))
  have hd : (Machine.reg w b - Machine.reg w a).toNat = b - a := by
    rw [← Machine.reg_sub (Nat.le_of_lt hab), Machine.toNat_reg, Nat.mod_eq_of_lt hlt]
  refine ⟨fun he => ?_, by rw [hd]; exact hgap⟩
  rw [he, BitVec.sub_self] at hd
  have : (0#w).toNat = 0 := by rw [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- **Sequence order is asymmetric** (for `w ≥ 1`): never both `x` before `y` and `y` before `x`. -/
theorem seqLt_asymm (hw : 1 ≤ w) {x y : BitVec w} (h : seqLt x y) : ¬seqLt y x := by
  intro h'
  have hx := x.isLt
  have hy := y.isLt
  have hh := half_add_half hw
  have hne : x.toNat ≠ y.toNat := fun e => h.1 (BitVec.eq_of_toNat_eq e)
  rcases Nat.lt_or_ge x.toNat y.toNat with hxy | hxy
  · have e1 : (y - x).toNat = y.toNat - x.toNat := Machine.toNat_sub_of_le (Nat.le_of_lt hxy)
    have e2 : (x - y).toNat = 2 ^ w - y.toNat + x.toNat := by
      rw [Machine.toNat_sub_wrap, Nat.mod_eq_of_lt (by omega)]
    have h1 := h.2
    have h2 := h'.2
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have hxy' : y.toNat < x.toNat := by omega
    have e1 : (x - y).toNat = x.toNat - y.toNat := Machine.toNat_sub_of_le (Nat.le_of_lt hxy')
    have e2 : (y - x).toNat = 2 ^ w - x.toNat + y.toNat := by
      rw [Machine.toNat_sub_wrap, Nat.mod_eq_of_lt (by omega)]
    have h1 := h.2
    have h2 := h'.2
    rw [e2] at h1
    rw [e1] at h2
    omega

theorem not_seqLt_self (x : BitVec w) : ¬seqLt x x := fun h => h.1 rfl

/-- Example: 16-bit sequence number 65535 precedes 2 after wrap-around (5 messages later). -/
theorem ex_seq_wrap : seqLt (65535#16) (2#16) ∧ ¬seqLt (2#16) (65535#16) := by decide

end Seq

/-- Example: 8 copies, met in turn by radios with none, spread 8 → (4,4) → (2,4,2) → … -/
theorem ex_spray :
    [0, 1, 2, 3].map (encounters [((0 : Nat), 1), (0, 2), (1, 3)] (indicator 0 8)) =
      [2, 2, 2, 2] := by decide

end CosmicCovenant.Relay
