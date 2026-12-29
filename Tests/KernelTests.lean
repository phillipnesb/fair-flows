import CosmicCovenant

/-!
# Kernel tests

Closed instances of the definitions, checked by kernel evaluation (`decide`), and a few runtime
checks pinned with `#guard_msgs`. They are chosen so that a wrong definition fails at least one of
them: the guard refuses as well as accepts, shocks exceed their buffer, floors bind, and columns
carry and borrow.

Every test is a named theorem, so it stays in the compiled module, where `Tests.Audit` checks it.
States are functions, so evaluation cost grows with nesting depth; the instances are kept shallow.
-/

namespace CosmicCovenant.KernelTests

open CosmicCovenant CosmicCovenant.Algebra CosmicCovenant.FFI CosmicCovenant.Codec
  CosmicCovenant.Network CosmicCovenant.Abstract CosmicCovenant.Examples

/-! ## The guard -/

/-- The guard's answers to the same eleven numbers: on 64-bit and 32-bit words, in its simplified
    form, and as the register program on 8 bits. -/
def guards (cf ch id sh b s p fm hm xm gm : Nat) : List Bool :=
  [guardToolCallSpec (UInt64.ofNat cf) (UInt64.ofNat ch) (UInt64.ofNat id) (UInt64.ofNat sh)
      (UInt64.ofNat b) (UInt64.ofNat s) (UInt64.ofNat p) (UInt64.ofNat fm) (UInt64.ofNat hm)
      (UInt64.ofNat xm) (UInt64.ofNat gm),
    guardToolCallSpec (UInt32.ofNat cf) (UInt32.ofNat ch) (UInt32.ofNat id) (UInt32.ofNat sh)
      (UInt32.ofNat b) (UInt32.ofNat s) (UInt32.ofNat p) (UInt32.ofNat fm) (UInt32.ofNat hm)
      (UInt32.ofNat xm) (UInt32.ofNat gm),
    guardToolCallSimple (UInt64.ofNat cf) (UInt64.ofNat ch) (UInt64.ofNat id) (UInt64.ofNat sh)
      (UInt64.ofNat b) (UInt64.ofNat s) (UInt64.ofNat p) (UInt64.ofNat fm) (UInt64.ofNat hm)
      (UInt64.ofNat xm) (UInt64.ofNat gm),
    Machine.guardBV (BitVec.ofNat 8 cf) (BitVec.ofNat 8 ch) (BitVec.ofNat 8 id) (BitVec.ofNat 8 sh)
      (BitVec.ofNat 8 b) (BitVec.ofNat 8 s) (BitVec.ofNat 8 p) (BitVec.ofNat 8 fm)
      (BitVec.ofNat 8 hm) (BitVec.ofNat 8 xm) (BitVec.ofNat 8 gm)]

theorem guard_accepts : guards 25 1 1 1 10 4 5 10 5 3 4 = [true, true, true, true] := by decide

-- Nothing to spare: `cf − id = fm`, `(ch + sh) − gm = hm`, `s = p` and `sh = xm`. The answer is
-- still yes. It is no with one unit more of `id`, `ch` or `s`, or of `sh` (with one less of `ch`,
-- so that no other test fails).
theorem guard_accepts_boundary : guards 25 6 15 3 10 5 5 10 5 3 4 = [true, true, true, true] := by
  decide
theorem guard_refuses_below_floor :
    guards 25 6 16 3 10 5 5 10 5 3 4 = [false, false, false, false] := by decide
theorem guard_refuses_harm :
    guards 25 7 15 3 10 5 5 10 5 3 4 = [false, false, false, false] := by decide
theorem guard_refuses_surplus :
    guards 25 6 15 3 10 6 5 10 5 3 4 = [false, false, false, false] := by decide
theorem guard_refuses_shock :
    guards 25 5 15 4 10 5 5 10 5 3 4 = [false, false, false, false] := by decide

-- With floor `0` the impact `id` may be all of `cf`, and no more.
theorem guard_accepts_full_impact :
    guards 25 1 25 1 10 4 5 0 5 3 4 = [true, true, true, true] := by decide
theorem guard_refuses_excess_impact :
    guards 25 1 26 1 10 4 5 0 5 3 4 = [false, false, false, false] := by decide

-- The sums `ch + sh` and `b + s` must fit the word: `2 ^ w − 1` does, `2 ^ w` does not.
theorem guard_harm_sum_fits :
    guardToolCallSpec (25 : UInt64) (0 - 2) 1 1 10 4 5 10 (0 - 1) 3 4 = true ∧
      guardToolCallSpec (25 : UInt32) (0 - 2) 1 1 10 4 5 10 (0 - 1) 3 4 = true ∧
      guardToolCallSimple (25 : UInt64) (0 - 2) 1 1 10 4 5 10 (0 - 1) 3 4 = true ∧
      Machine.guardBV 25#8 254#8 1#8 1#8 10#8 4#8 5#8 10#8 255#8 3#8 4#8 = true := by decide
theorem guard_refuses_harm_overflow :
    guardToolCallSpec (25 : UInt64) (0 - 1) 1 1 10 4 5 10 (0 - 1) 3 4 = false ∧
      guardToolCallSpec (25 : UInt32) (0 - 1) 1 1 10 4 5 10 (0 - 1) 3 4 = false ∧
      guardToolCallSimple (25 : UInt64) (0 - 1) 1 1 10 4 5 10 (0 - 1) 3 4 = false ∧
      Machine.guardBV 25#8 255#8 1#8 1#8 10#8 4#8 5#8 10#8 255#8 3#8 4#8 = false := by decide
theorem guard_benefit_sum_fits :
    guardToolCallSpec (25 : UInt64) 1 1 1 (0 - 5) 4 5 10 5 3 4 = true ∧
      guardToolCallSpec (25 : UInt32) 1 1 1 (0 - 5) 4 5 10 5 3 4 = true ∧
      guardToolCallSimple (25 : UInt64) 1 1 1 (0 - 5) 4 5 10 5 3 4 = true ∧
      Machine.guardBV 25#8 1#8 1#8 1#8 251#8 4#8 5#8 10#8 5#8 3#8 4#8 = true := by decide
theorem guard_refuses_benefit_overflow :
    guardToolCallSpec (25 : UInt64) 1 1 1 (0 - 4) 4 5 10 5 3 4 = false ∧
      guardToolCallSpec (25 : UInt32) 1 1 1 (0 - 4) 4 5 10 5 3 4 = false ∧
      guardToolCallSimple (25 : UInt64) 1 1 1 (0 - 4) 4 5 10 5 3 4 = false ∧
      Machine.guardBV 25#8 1#8 1#8 1#8 252#8 4#8 5#8 10#8 5#8 3#8 4#8 = false := by decide

/-! ## The two pair updates -/

/-- The recipient's new value: on 64-bit and 32-bit words, as the register program on 8 bits, and
    in `ℕ`. Arguments: donor, recipient, shock, floor, buffer. -/
def recipients (df rf sh fm gm : Nat) : List Nat :=
  [(routeAidSpec (UInt64.ofNat df) (UInt64.ofNat rf) (UInt64.ofNat sh) (UInt64.ofNat fm)
      (UInt64.ofNat gm)).toNat,
    (routeAidSpec (UInt32.ofNat df) (UInt32.ofNat rf) (UInt32.ofNat sh) (UInt32.ofNat fm)
      (UInt32.ofNat gm)).toNat,
    (Machine.routeAidBV (BitVec.ofNat 8 df) (BitVec.ofNat 8 rf) (BitVec.ofNat 8 sh)
      (BitVec.ofNat 8 fm) (BitVec.ofNat 8 gm)).toNat,
    perturbedShift fm sh gm (fun i : Bool => if i then df else rf) true false false]

/-- The donor's new value in the same four forms. Arguments: donor, recipient, floor. -/
def donors (df rf fm : Nat) : List Nat :=
  [(routeAidDonorSpec (UInt64.ofNat df) (UInt64.ofNat rf) (UInt64.ofNat fm)).toNat,
    (routeAidDonorSpec (UInt32.ofNat df) (UInt32.ofNat rf) (UInt32.ofNat fm)).toNat,
    (Machine.routeAidDonorBV (BitVec.ofNat 8 df) (BitVec.ofNat 8 rf) (BitVec.ofNat 8 fm)).toNat,
    guardedShift fm (fun i : Bool => if i then df else rf) true false true]

-- A shock costs nothing up to the buffer and one for one beyond it, but it never takes the
-- recipient below the floor.
theorem recipient_shock_absorbed : recipients 40 12 1 10 4 = [26, 26, 26, 26] := by decide
theorem recipient_shock_at_buffer : recipients 40 12 4 10 4 = [26, 26, 26, 26] := by decide
theorem recipient_shock_past_buffer : recipients 40 12 9 10 4 = [21, 21, 21, 21] := by decide
theorem recipient_shock_clipped : recipients 40 12 30 10 4 = [10, 10, 10, 10] := by decide

-- A recipient below the floor is lifted to it, by more than the donor gives: 12 and 0 become 10 and
-- 10.
theorem recipient_lifted : recipients 12 0 0 10 0 = [10, 10, 10, 10] := by decide
theorem donor_of_lifted : donors 12 0 10 = [10, 10, 10, 10] := by decide

-- The donor gives half the gap rounded down, nothing below its own floor, and nothing to a richer
-- recipient.
theorem donor_gives_half : donors 40 12 10 = [26, 26, 26, 26] := by decide
theorem donor_floor_met : donors 40 12 26 = [26, 26, 26, 26] := by decide
theorem donor_floor_binds : donors 40 12 35 = [35, 35, 35, 35] := by decide
theorem donor_below_floor : donors 8 0 10 = [8, 8, 8, 8] := by decide
theorem donor_poorer : donors 12 40 10 = [12, 12, 12, 12] := by decide
theorem recipient_richer : recipients 12 40 0 10 0 = [40, 40, 40, 40] := by decide
theorem gap_one :
    donors 13 12 10 = [13, 13, 13, 13] ∧ recipients 13 12 0 10 0 = [12, 12, 12, 12] := by decide
theorem gap_two :
    donors 14 12 10 = [13, 13, 13, 13] ∧ recipients 14 12 0 10 0 = [13, 13, 13, 13] := by decide
theorem gap_three :
    donors 15 12 10 = [14, 14, 14, 14] ∧ recipients 15 12 0 10 0 = [13, 13, 13, 13] := by decide

-- At the top of the range: `2 ^ w − 1` and `2 ^ w − 5` become `2 ^ w − 3` twice.
theorem top_of_range :
    routeAidDonorSpec (0 - 1 : UInt64) (0 - 5) 10 = 0 - 3 ∧
      routeAidSpec (0 - 1 : UInt64) (0 - 5) 0 10 0 = 0 - 3 ∧
      routeAidDonorSpec (0 - 1 : UInt32) (0 - 5) 10 = 0 - 3 ∧
      routeAidSpec (0 - 1 : UInt32) (0 - 5) 0 10 0 = 0 - 3 ∧
      Machine.routeAidDonorBV 255#8 251#8 10#8 = 253#8 ∧
      Machine.routeAidBV 255#8 251#8 0#8 10#8 0#8 = 253#8 := by decide

-- For the fixed-width types, `toBits` is `toBitVec`.
theorem toBits_uint64 (x : UInt64) : Machine.toBits x = x.toBitVec := rfl
theorem toBits_uint32 (x : UInt32) : Machine.toBits x = x.toBitVec := rfl
theorem toBits_usize (x : USize) : Machine.toBits x = x.toBitVec := rfl
theorem toBits_bitVec {w : Nat} (x : BitVec w) : Machine.toBits x = x := rfl

-- `USize` has the opaque width `System.Platform.numBits`, so `decide` cannot evaluate it; the
-- theorems for all machine words cover it. These runtime checks fail the build if the output
-- changes. They run the Lean definitions, not the C functions.
/-- info: (true, false) -/
#guard_msgs in
#eval (guardToolCallSpec (25 : USize) 1 1 1 10 4 5 10 5 3 4,
  guardToolCallSpec (25 : USize) 1 1 1 10 6 5 10 5 3 4)

/-- info: [26, 21, 10] -/
#guard_msgs in
#eval [(routeAidSpec (40 : USize) 12 1 10 4).toNat, (routeAidSpec (40 : USize) 12 9 10 4).toNat,
  (routeAidSpec (40 : USize) 12 30 10 4).toNat]

/-- info: [26, 35] -/
#guard_msgs in
#eval [(routeAidDonorSpec (40 : USize) 12 10).toNat, (routeAidDonorSpec (40 : USize) 12 35).toNat]

/-! ## Moves and sweeps on states

The states and schedules of the running example come from `CosmicCovenant.Examples`: accounts
`(40, 12, 20)`, moves `0 → 1` then `2 → 1`. -/

-- A schedule is supported if both accounts of every move are listed; there is no account 3. (Proved
-- by hand: `decide` on membership brings in `Classical.choice` on Lean 4.36.)
theorem schedule_support : Supported pop sched ∧ ¬Supported pop [(0, 3)] :=
  ⟨fun e he => match e, he with
    | _, .head _ => ⟨.head _, .tail _ (.head _)⟩
    | _, .tail _ (.head _) => ⟨.tail _ (.tail _ (.head _)), .tail _ (.head _)⟩,
    fun h => match (h (0, 3) (.head _)).2 with
    | .tail _ (.tail _ (.tail _ h)) => nomatch h⟩

-- With floor 35 account 0 can spare only 5, and account 2 nothing.
theorem sweep_floor_binds :
    pop.map (sweep 35 sched F0) = [35, 17, 20] ∧
      pop.map (fun i => (Machine.sweepBV 35#8 sched R0 i).toNat) = [35, 17, 20] := by decide

-- From states at or above the floor, the pair updates in a loop are the sweep.
theorem routeSweep_running :
    pop.map (fun i => (routeSweep (10 : UInt64) sched (fun i => UInt64.ofNat (F0 i)) i).toNat) =
        [26, 26, 20] ∧
      pop.map (fun i => (routeSweep 10#8 sched R0 i).toNat) = [26, 26, 20] := by decide

-- Below the floor they are not: from `(12, 0)` with floor 10 the sweeps give `(10, 2)`, and the
-- pair updates give `(10, 10)`.
theorem below_floor_differs :
    [0, 1].map (sweep 10 [(0, 1)] (fun i => if i = 0 then 12 else 0)) = [10, 2] ∧
      [0, 1].map (fun i =>
        (Machine.sweepBV 10#8 [(0, 1)] (fun i => if i = 0 then 12#8 else 0#8) i).toNat) = [10, 2] ∧
      [0, 1].map (fun i =>
        (routeSweep (10 : UInt64) [(0, 1)] (fun i => if i = 0 then 12 else 0) i).toNat) =
        [10, 10] ∧
      [0, 1].map (fun i =>
        (routeSweep 10#8 [(0, 1)] (fun i => if i = 0 then 12#8 else 0#8) i).toNat) = [10, 10] := by
  decide

-- With a total below `n · c` the outcome of `sweep_reaches_profile` is not reached: with floor 5
-- and accounts holding 3 and 0 no move is allowed, so the state is fixed without being balanced.
-- With floor 0 the same state moves. In registers too (`sweepBV_eq_self_iff`).
theorem below_floor_stuck :
    [0, 1].map (sweep 5 [(0, 1), (1, 0)] (fun i => if i = 0 then 3 else 0)) = [3, 0] ∧
      [0, 1].map (fun i =>
        (Machine.sweepBV 5#8 [(0, 1), (1, 0)] (fun i => if i = 0 then 3#8 else 0#8) i).toNat) =
        [3, 0] ∧
      [0, 1].map (sweep 0 [(0, 1), (1, 0)] (fun i => if i = 0 then 3 else 0)) = [2, 1] := by decide

-- One sweep depends on the order of the moves. From `(9, 0, 0)` the moves `0 → 1`, `1 → 2` give
-- `(5, 2, 2)`, and in the other order `(5, 4, 0)`; both settle at `(4, 3, 2)` after one more sweep.
-- Two orders that settle in different states are under `outcomes_differ` below.
theorem one_sweep_order :
    pop.map (sweep 0 [(0, 1), (1, 2)] (fun i => if i = 0 then 9 else 0)) = [5, 2, 2] ∧
      pop.map (sweep 0 [(1, 2), (0, 1)] (fun i => if i = 0 then 9 else 0)) = [5, 4, 0] := by decide
theorem one_sweep_order_settles :
    [2, 3].map (fun k =>
        pop.map (iter (sweep 0 [(0, 1), (1, 2)]) k (fun i => if i = 0 then 9 else 0))) =
        [[4, 3, 2], [4, 3, 2]] ∧
      [2, 3].map (fun k =>
        pop.map (iter (sweep 0 [(1, 2), (0, 1)]) k (fun i => if i = 0 then 9 else 0))) =
        [[4, 3, 2], [4, 3, 2]] := by decide

-- The checksum does not see a wrong move: taking 6 from a register that holds 5 and giving them to
-- one that holds 255 wraps both and leaves the sum as it was. It does see one changed register.
theorem checksum_blind :
    let F : Nat → BitVec 8 := fun i => if i = 0 then 5#8 else 255#8
    let G : Nat → BitVec 8 := fun i => if i = 0 then F 0 - 6#8 else F 1 + 6#8
    [0, 1].map (fun i => (G i).toNat) = [255, 5] ∧ Machine.regSum [0, 1] F = 4#8 ∧
      Machine.regSum [0, 1] G = 4#8 ∧
      Machine.regSum [0, 1] (fun i => if i = 0 then 6#8 else F i) = 5#8 := by decide

/-! ## Shocks on states -/

/-- Donor 40, recipient 12, one bystander at 20, floor 10. -/
def shocked (e b : Nat) : List Nat := pop.map (perturbedShift 10 e b F0 0 1)

theorem state_shock_absorbed :
    shocked 4 4 = [26, 26, 20] ∧ perturbLoss 10 4 4 F0 0 1 = 0 := by decide
theorem state_shock_past_buffer :
    shocked 9 4 = [26, 21, 20] ∧ perturbLoss 10 9 4 F0 0 1 = 5 := by decide
theorem state_shock_clipped :
    shocked 30 4 = [26, 10, 20] ∧ perturbLoss 10 30 4 F0 0 1 = 16 := by decide

/-- Two shocks: 9 against a buffer of 4 on `0 → 1`, then 3 against a buffer of 1 on `2 → 1`. -/
def stream : List (ShockEvent Nat) := [⟨0, 1, 9, 4⟩, ⟨2, 1, 3, 1⟩]

theorem stream_loses_net_shock :
    pop.map (shockStreamStep 10 stream F0) = [26, 19, 20] ∧ totalNetShock stream = 7 ∧
      sumOver pop F0 = 72 ∧ sumOver pop (shockStreamStep 10 stream F0) = 65 := by decide

/-! ## By hand -/

-- The floor binds: 40 above 35 leaves 5 to give, less than half the gap. In base 2 as well.
theorem transfer_floor_binds :
    Columns.transfer 10 [4, 0] [1, 2] [3, 5] = [0, 5] ∧
      Columns.transfer 2 [1, 0, 1, 0, 0, 0] [1, 1, 0, 0] [1, 0, 0, 0, 1, 1] =
        [0, 0, 0, 1, 0, 1] := by decide
-- Gaps of 3, 1 and −28.
theorem transfer_small_gaps :
    Columns.transfer 10 [1, 5] [1, 2] [1, 0] = [0, 1] ∧
      Columns.transfer 10 [1, 3] [1, 2] [1, 0] = [0, 0] ∧
      Columns.transfer 10 [1, 2] [4, 0] [1, 0] = [] := by decide

theorem add_carries :
    Columns.add 10 [9, 9, 5] [7] = [1, 0, 0, 2] ∧ Columns.add 2 [1, 1, 1] [1] = [1, 0, 0, 0] ∧
      Columns.addColumns 10 2 1 [9, 9] [0] = ([0, 0], 1) := by decide
theorem tsub_borrows :
    Columns.tsub 10 [1, 0, 0, 0] [1] = [0, 9, 9, 9] ∧
      Columns.tsub 2 [1, 0, 0, 0] [1] = [0, 1, 1, 1] ∧
      Columns.tsub 10 [1, 2] [1, 2] = [0, 0] ∧ Columns.tsub 10 [1, 2] [1, 3] = [] := by decide
theorem lt_at_equality :
    Columns.lt 10 [1, 2] [1, 3] = true ∧ Columns.lt 10 [1, 2] [1, 2] = false ∧
      Columns.lt 10 [1, 3] [1, 2] = false ∧ Columns.lt 10 [9] [1, 0] = true := by decide
theorem short_division :
    Columns.shortDiv 10 7 0 [1, 0, 0] = ([0, 1, 4], 2) ∧
      Columns.shortDiv 2 2 1 [0, 1, 1] = ([1, 0, 1], 1) ∧
      Columns.halve 10 [7, 0, 1] = [3, 5, 0] := by decide
theorem numerals :
    Numerals.toDigits 10 0 = [0] ∧ Numerals.toDigits 10 9 = [9] ∧ Numerals.toDigits 10 10 = [1, 0] ∧
      Numerals.toDigits 16 2144 = [8, 6, 0] ∧ Numerals.ofDigits 16 [8, 6, 0] = 2144 ∧
      Numerals.ofDigits 10 [0, 0, 7] = 7 := by decide

-- Both gates, on all eight inputs: the digit and what is carried (borrowed) into the next column.
theorem full_adder_table : ∀ x y c : Bool,
    x.toNat + y.toNat + c.toNat =
      (Columns.fullAdder x y c).1.toNat + 2 * (Columns.fullAdder x y c).2.toNat := by decide
theorem full_subtractor_table : ∀ x y b : Bool,
    x.toNat + 2 * (Columns.fullSubtractor x y b).2.toNat =
      (Columns.fullSubtractor x y b).1.toNat + y.toNat + b.toNat := by decide
theorem ripple_chains :
    Columns.ripple Columns.fullAdder 3 true [true, true, false] [true] =
        ([true, false, true], false) ∧
      Columns.ripple Columns.fullSubtractor 3 false [false, false] [true] =
        ([true, true, true], true) := by decide

/-! ## Registers -/

theorem register_primitives :
    Machine.bmin 12#8 40#8 = 12#8 ∧ Machine.bmin 40#8 12#8 = 12#8 ∧ Machine.bmax 12#8 40#8 = 40#8 ∧
      Machine.bmax 40#8 12#8 = 40#8 ∧ Machine.halve 29#8 = 14#8 ∧ Machine.halve 255#8 = 127#8 ∧
      Machine.tsub 12#8 12#8 = 0#8 := by decide
theorem halfGapBV_edges :
    Machine.halfGapBV 13#8 12#8 = 0#8 ∧ Machine.halfGapBV 14#8 12#8 = 1#8 ∧
      Machine.halfGapBV 12#8 40#8 = 0#8 ∧ Machine.halfGapBV 1#8 40#8 = 0#8 ∧
      Machine.halfGapBV 255#8 0#8 = 127#8 := by decide
theorem addFits_edges :
    Machine.addFits 155#8 100#8 ∧ ¬Machine.addFits 156#8 100#8 ∧ Machine.addFits 255#8 0#8 ∧
      ¬Machine.addFits 255#8 1#8 := by decide

/-! ## The network -/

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

theorem mass_of_either_listing :
    totalMass symPop symState = 72 ∧ totalMass symPopPermuted symState = 72 := by decide
theorem energy_of_either_listing :
    systemEnergy symPop symState = 2144 ∧ systemEnergy symPopPermuted symState = 2144 := by decide

theorem mass_after_five_epochs :
    totalMass symPop (iteratedScheduleStep 10 symSchedule 5 symState) = 72 := by decide
theorem energy_after_five_epochs :
    systemEnergy symPop (iteratedScheduleStep 10 symSchedule 5 symState) = 1752 := by decide

-- One epoch settles this state; every scheduled pair is balanced after it, and not before.
theorem settled_after_one_epoch :
    symPop.agents.map symState = [40, 12, 20] ∧
      symPop.agents.map (iteratedScheduleStep 10 symSchedule 1 symState) = [26, 26, 20] ∧
      symPop.agents.map (iteratedScheduleStep 10 symSchedule 2 symState) = [26, 26, 20] := by decide
theorem balanced_after_one_epoch :
    (∀ e ∈ symSchedule, iteratedScheduleStep 10 symSchedule 1 symState e.1 ≤
      iteratedScheduleStep 10 symSchedule 1 symState e.2 + 1) ∧
      ¬∀ e ∈ symSchedule, symState e.1 ≤ symState e.2 + 1 := by
  decide

-- Raw potential 2144 against excess 416: the epoch bounds are 1072 and 208.
theorem excess_of_symState : excessPotential symPop.agents symState = 416 := by decide

/-! ## Outcomes on a complete schedule -/

def trio : List String := ["a", "b", "c"]
def trioState : String → Nat
  | "a" => 4
  | _   => 0
def trioComplete : List (String × String) :=
  [("a", "b"), ("a", "c"), ("b", "a"), ("b", "c"), ("c", "a"), ("c", "b")]

-- Two orders of a complete schedule settle in different states with the same profile, two agents at
-- `4 / 3 = 1` and one at `2`, as `sweep_reaches_profile` predicts.
theorem outcomes_differ :
    trio.map (sweep 0 trioComplete trioState) = [1, 2, 1] ∧
      trio.map (sweep 0 trioComplete.reverse trioState) = [1, 1, 2] := by decide
theorem outcomes_settled :
    trio.map (iter (sweep 0 trioComplete) 2 trioState) = [1, 2, 1] ∧
      trio.map (iter (sweep 0 trioComplete.reverse) 2 trioState) = [1, 1, 2] := by decide
theorem outcomes_profile :
    countVal trio (sweep 0 trioComplete trioState) 1 = 2 ∧
      countVal trio (sweep 0 trioComplete.reverse trioState) 1 = 2 ∧
      countVal trio (sweep 0 trioComplete trioState) 2 = 1 ∧
      countVal trio (sweep 0 trioComplete.reverse trioState) 2 = 1 := by decide

-- Moves in any order: going round and round makes 2 productive moves, within the bound `11 / 2`.
def rotation : Nat → String × String := fun t =>
  if t % 3 = 0 then ("a", "b") else if t % 3 = 1 then ("b", "c") else ("c", "a")
theorem rotation_productive :
    excessPotential trio trioState = 11 ∧ productiveCount 0 rotation trioState 6 = 2 := by decide

/-! ## The game -/

theorem payoff_table :
    payoff .Care .Care 5 4 3 = 5 ∧ payoff .Care .Defect 5 4 3 = 0 ∧ payoff .Defect .Care 5 4 3 = 6 ∧
      payoff .Defect .Defect 5 4 3 = 0 := by decide
theorem payoff_on_pairs :
    payoff .Defect .Care ((10, 20) : Nat × Nat) (4, 8) (5, 10) = (9, 18) ∧
      payoff .Care .Care ((10, 20) : Nat × Nat) (4, 8) (5, 10) = (10, 20) := by decide

-- Against grim trigger with no penalty, defecting with 2 rounds left does not pay (`4 ≤ 2 · 5`),
-- and defecting in the last round does.
theorem grim_trigger :
    iteratedPayoff (grimDeviation 3 2) 5 4 0 = 24 ∧
      iteratedPayoff (List.replicate 6 (Strategy.Care, Strategy.Care)) 5 4 0 = 30 ∧
      iteratedPayoff (grimDeviation 3 0) 5 4 0 = 24 ∧
      iteratedPayoff (List.replicate 4 (Strategy.Care, Strategy.Care)) 5 4 0 = 20 := by decide

/-! ## Averages, integers, digits -/

-- Exact averaging at doubled resolution, bystander included: the total 72 becomes 144.
theorem averaging :
    pop.map (averageStep F0 0 1) = [52, 52, 40] ∧ sumOver pop (averageStep F0 0 1) = 144 := by
  decide

-- Integer states: negative values are fine; the total `−2` is conserved.
def intState : String → Int
  | "a" => -7
  | "b" => 5
  | _   => 0
theorem integer_sweep : trio.map (intSweep [("b", "a"), ("b", "c")] intState) = [-1, -1, 0] ∧
    intSum trio intState = -2 ∧ intSum trio (intSweep [("b", "a"), ("b", "c")] intState) = -2 := by
  decide

-- The digits of `180 = 2·64 + 3·16 + 1·4 + 0`, least significant first.
theorem quaternary_digits :
    [0, 1, 2, 3].map (fun i : Fin 4 => (encodeByteQuat 180 i).val) = [0, 1, 3, 2] ∧
      decodeByteQuat (encodeByteQuat 180) = 180 := by decide

-- The older name still takes the arguments it used to take.
set_option linter.deprecated false in
example (P : Population String) (hne : P.agents ≠ []) (sched : List (String × String))
    (hValid : ValidSchedule P sched) (hC : Complete P.agents sched) (F : String → Nat) :
    ∃ k ≤ excessPotential P.agents F / 2, ∀ i ∈ P.agents,
      P.agents.length * iteratedScheduleStep 0 sched k F i < totalMass P F + P.agents.length ∧
        totalMass P F < P.agents.length * iteratedScheduleStep 0 sched k F i + P.agents.length :=
  iteratedScheduleStep_reaches_mean P hne 0 sched hValid hC F (fun _ => Nat.zero_le _)

-- A round that sends nothing need not be the last: round 0 is quiet and round 1 sends.
example : [1, 2, 3, 4].map (Commons.busyRounds 0
    (fun k => if k % 2 = 0 then [((1 : Nat), 0, id)] else [(0, 1, id)])
    (fun i => if i = 0 then 4 else 0)) = [0, 1, 1, 1] := by decide

-- A limit on copies misses among infinitely many devices too.
example (R : Timetable.Rule 0) (hR : ∀ s, (R.holders s).length ≤ 1) :
    ∃ s, s.length = 2 ∧ Timetable.Journey 0 s 7 ∧ ¬R.reaches (7 : Nat) s :=
  Timetable.limited_copies_miss (l := [0, 1, 2]) (by decide) (by decide) (by decide) R hR

end CosmicCovenant.KernelTests
