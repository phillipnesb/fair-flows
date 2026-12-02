import CosmicCovenant

/-!
# Kernel tests

Closed instances checked by kernel evaluation (`decide`), plus runtime checks pinned with
`#guard_msgs`. States are functions, so evaluation cost grows with nesting depth; the
instances are kept shallow.
-/

namespace CosmicCovenant.KernelTests

open CosmicCovenant CosmicCovenant.Algebra CosmicCovenant.FFI CosmicCovenant.Codec
  CosmicCovenant.Network CosmicCovenant.Abstract

example : guardToolCallSpec (25 : UInt64) 1 1 1 10 4 5 10 5 3 4 = true := by decide
example : guardToolCallSpec (25 : UInt32) 1 1 1 10 4 5 10 5 3 4 = true := by decide
example : routeAidSpec (40 : UInt64) 12 1 10 4 = 26 := by decide
example : routeAidSpec (40 : UInt32) 12 1 10 4 = 26 := by decide

example :
    (routeAidDonorSpec (40 : UInt64) 12 10).toNat +
      (routeAidSpec (40 : UInt64) 12 1 10 4).toNat = 52 := by decide
example :
    (routeAidDonorSpec (40 : UInt32) 12 10).toNat +
      (routeAidSpec (40 : UInt32) 12 1 10 4).toNat = 52 := by decide

-- `USize` has the opaque width `System.Platform.numBits`, so `decide` cannot evaluate it; the
-- width-generic theorems cover it. These runtime checks fail the build if the output changes.
/-- info: true -/
#guard_msgs in
#eval guardToolCallSpec (25 : USize) 1 1 1 10 4 5 10 5 3 4

/-- info: 26 -/
#guard_msgs in
#eval (routeAidSpec (40 : USize) 12 1 10 4).toNat

/-- info: 52 -/
#guard_msgs in
#eval (routeAidDonorSpec (40 : USize) 12 10).toNat + (routeAidSpec (40 : USize) 12 1 10 4).toNat

example :
    payoff .Defect .Care ((10, 20) : Nat × Nat) (4, 8) (5, 10) ≤
      payoff .Care .Care ((10, 20) : Nat × Nat) (4, 8) (5, 10) :=
  care_nash_equilibrium ⟨by decide, by decide⟩

def symPop : Population String :=
  { agents := ["alpha", "beta", "gamma"], nodup := by decide }

def symPopPermuted : Population String :=
  { agents := ["gamma", "alpha", "beta"], nodup := by decide }

def symState : String → Nat
  | "alpha" => 40
  | "beta"  => 12
  | "gamma" => 20
  | _       => 10

def symSchedule : List (String × String) := [("alpha", "beta"), ("gamma", "beta")]

theorem symSchedule_valid : ValidSchedule symPop symSchedule := by
  intro e he
  have hα : "alpha" ∈ symPop.agents := List.mem_cons.mpr (Or.inl rfl)
  have hβ : "beta" ∈ symPop.agents := List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have hγ : "gamma" ∈ symPop.agents :=
    List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨hα, hβ⟩
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨hγ, hβ⟩
  · exact nomatch he

example : totalMass symPop symState = totalMass symPopPermuted symState := by decide
example : systemEnergy symPop symState = systemEnergy symPopPermuted symState := by decide

example : totalMass symPop (iteratedScheduleStep 10 symSchedule 5 symState) = 72 := by decide
example :
    systemEnergy symPop (iteratedScheduleStep 10 symSchedule 5 symState) ≤
      systemEnergy symPop symState := by
  decide

example :
    ∃ k ≤ systemEnergy symPop symState,
      IsScheduleFixedPoint 10 symSchedule (iteratedScheduleStep 10 symSchedule k symState) :=
  iteratedScheduleStep_converges symPop 10 symSchedule symSchedule_valid
    (systemEnergy symPop symState) symState (Nat.le_refl _)

-- The schedule is balanced after one epoch (equilibrium characterisation, II.2).
example :
    ∀ e ∈ symSchedule, iteratedScheduleStep 10 symSchedule 1 symState e.1 ≤
      iteratedScheduleStep 10 symSchedule 1 symState e.2 + 1 := by
  decide

-- Raw potential 2144 versus excess energy 416: epoch bounds 1072 versus 208.
example : systemEnergy symPop symState = 2144 := by decide
example : Abstract.excessPotential symPop.agents symState = 416 := by decide

-- The final state depends on the order of the schedule (a genuine limit, not a gap).
example : Abstract.sweep 0 [((0 : Nat), 1), (1, 2)] (fun i => if i = 0 then 9 else 0) 2 = 2 := by
  decide
example : Abstract.sweep 0 [((1 : Nat), 2), (0, 1)] (fun i => if i = 0 then 9 else 0) 2 = 0 := by
  decide

-- Below the floor the equilibrium and profile theorems do not apply (they assume `c ≤ f i`):
-- with floor 5 and accounts holding 3 and 0, no move is allowed, so the state is fixed without
-- being balanced. With floor 0 the same state moves.
example : Abstract.sweep 5 [((0 : Nat), 1), (1, 0)] (fun i => if i = 0 then 3 else 0) 0 = 3 := by
  decide
example : Abstract.sweep 5 [((0 : Nat), 1), (1, 0)] (fun i => if i = 0 then 3 else 0) 1 = 0 := by
  decide
example : Abstract.sweep 0 [((0 : Nat), 1), (1, 0)] (fun i => if i = 0 then 3 else 0) 0 = 2 := by
  decide


-- Guard simplification agrees on a closed instance.
example : guardToolCallSimple (25 : UInt64) 1 1 1 10 4 5 10 5 3 4 = true := by decide

-- Outcome profile: two orders of a complete schedule give different assignments but the same
-- profile (two agents at `S / n = 1`, one at `1 + 1`), as `countVal_eq` predicts.
def trio : List String := ["a", "b", "c"]
def trioState : String → Nat
  | "a" => 4
  | _   => 0
def trioComplete : List (String × String) :=
  [("a", "b"), ("a", "c"), ("b", "a"), ("b", "c"), ("c", "a"), ("c", "b")]

example : trio.map (sweep 0 trioComplete trioState) = [1, 2, 1] := by decide
example : trio.map (sweep 0 trioComplete.reverse trioState) = [1, 1, 2] := by decide
example : countVal trio (sweep 0 trioComplete trioState) 1 =
    countVal trio (sweep 0 trioComplete.reverse trioState) 1 := by decide
example : countVal trio (sweep 0 trioComplete trioState) 2 =
    countVal trio (sweep 0 trioComplete.reverse trioState) 2 := by decide

-- Any order: an adversarial rotation makes 2 productive steps, within the bound 11 / 2.
def rotation : Nat → String × String := fun t =>
  if t % 3 = 0 then ("a", "b") else if t % 3 = 1 then ("b", "c") else ("c", "a")
example : excessPotential trio trioState = 11 := by decide
example : productiveCount 0 rotation trioState 6 = 2 := by decide

-- Grim trigger with no penalty (`P = 0`): defecting with 2 rounds left is unprofitable
-- (`S = 4 ≤ 2 · B`), defecting in the last round is profitable (`S > P`).
example : iteratedPayoff (grimDeviation 3 2) 5 4 0 = 24 := by decide
example : iteratedPayoff (List.replicate 6 (Strategy.Care, Strategy.Care)) 5 4 0 = 30 := by
  decide
example : iteratedPayoff (List.replicate 4 (Strategy.Care, Strategy.Care)) 5 4 0 <
    iteratedPayoff (grimDeviation 3 0) 5 4 0 := by decide

-- Exact averaging at doubled resolution conserves the doubled total (4 ↦ 8).
example : trio.map (averageStep trioState "a" "b") = [4, 4, 0] := by decide

-- Integer states: negative values are fine; the integer total `−2` is conserved.
def intState : String → Int
  | "a" => -7
  | "b" => 5
  | _   => 0
example : trio.map (intSweep [("b", "a"), ("b", "c")] intState) = [-1, -1, 0] := by decide

theorem all_radix_words_roundtrip (R K : Nat) [NeZero R] (w : RadixWord R K) :
    encodeNat R K (decodeNat R w) = w :=
  encodeNat_decodeNat R w

theorem all_bytes_quat_roundtrip : ∀ b : UInt8, decodeByteQuat (encodeByteQuat b) = b :=
  byte_quat_roundtrip

theorem all_quats_byte_roundtrip : ∀ q : QuatByte, encodeByteQuat (decodeByteQuat q) = q :=
  quat_byte_roundtrip

end CosmicCovenant.KernelTests
