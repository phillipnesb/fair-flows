import CosmicCovenant

/-! Differential test: the linked C implementation (`c/ccp.c`) against the Lean
specifications, on edge values near `2 ^ w`, exhaustive small values and random draws. -/

open CosmicCovenant.FFI

def edges : Array USize :=
  #[0, 1, 2, 3, 4, 5, 10, 12, 40, 1000,
    USize.ofNat (2 ^ 31), USize.ofNat (2 ^ 32 - 1), USize.ofNat (2 ^ 32),
    USize.ofNat (2 ^ 63 - 1), USize.ofNat (2 ^ 63), USize.ofNat (2 ^ 63 + 1),
    (0 : USize) - 4, (0 : USize) - 3, (0 : USize) - 2, (0 : USize) - 1]

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Draw a register value: an edge value, a small value, or a full-range value. -/
def draw (s : UInt64) : USize × UInt64 :=
  let s1 := lcg s
  let s2 := lcg s1
  let pick := (s1 >>> 33).toNat % 3
  let r := s2.toNat
  let v : USize :=
    if pick == 0 then edges[r % edges.size]!
    else if pick == 1 then USize.ofNat (r % 64)
    else USize.ofNat r
  (v, s2)

def main : IO UInt32 := do
  IO.println s!"platform bits: {System.Platform.numBits}"
  let mut checked : Nat := 0
  let mut bad : Nat := 0
  -- 1. Exhaustive over the edge set for the two routing entry points (20^5 + 20^3 cases).
  for df in edges do
    for rf in edges do
      for fm in edges do
        if ccpRouteAidDonor df rf fm != routeAidDonorSpec df rf fm then
          bad := bad + 1
          IO.println s!"donor mismatch {df} {rf} {fm}"
        checked := checked + 1
        for sh in edges do
          for gm in edges do
            if ccpRouteAid df rf sh fm gm != routeAidSpec df rf sh fm gm then
              bad := bad + 1
              if bad ≤ 5 then IO.println s!"route mismatch {df} {rf} {sh} {fm} {gm}"
            checked := checked + 1
  -- 2. Exhaustive over 0..7 for the routing entry points (8^5 cases).
  for df in List.range 8 do
    for rf in List.range 8 do
      for sh in List.range 8 do
        for fm in List.range 8 do
          for gm in List.range 8 do
            let a := USize.ofNat df; let b := USize.ofNat rf; let c := USize.ofNat sh
            let d := USize.ofNat fm; let e := USize.ofNat gm
            if ccpRouteAid a b c d e != routeAidSpec a b c d e then bad := bad + 1
            checked := checked + 1
  -- 3. Random mixed draws for all three entry points.
  let mut s : UInt64 := 0x2545F4914F6CDD1D
  for _ in [0:1000000] do
    let mut xs : Array USize := #[]
    for _ in [0:11] do
      let (x, s') := draw s
      s := s'
      xs := xs.push x
    let a := xs[0]!; let b := xs[1]!; let c := xs[2]!; let d := xs[3]!; let e := xs[4]!
    let f := xs[5]!; let g := xs[6]!; let h := xs[7]!; let i := xs[8]!; let j := xs[9]!
    let k := xs[10]!
    let g1 := ccpGuardToolCall a b c d e f g h i j k
    let g2 := guardToolCallSpec a b c d e f g h i j k
    if g1 != g2 then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"guard mismatch {xs}"
    if ccpRouteAid a b c d e != routeAidSpec a b c d e then
      bad := bad + 1
    if ccpRouteAidDonor a b d != routeAidDonorSpec a b d then
      bad := bad + 1
    checked := checked + 3
  -- 4. Guard: exhaustive over a 4-value edge set (4^11 cases).
  let g4 : Array USize := #[0, 1, (0 : USize) - 1, USize.ofNat (2 ^ 63)]
  for idx in [0:4 ^ 11] do
    let dg (j : Nat) : USize := g4[(idx / 4 ^ j) % 4]!
    if ccpGuardToolCall (dg 0) (dg 1) (dg 2) (dg 3) (dg 4) (dg 5) (dg 6) (dg 7) (dg 8) (dg 9)
          (dg 10) !=
        guardToolCallSpec (dg 0) (dg 1) (dg 2) (dg 3) (dg 4) (dg 5) (dg 6) (dg 7) (dg 8) (dg 9)
          (dg 10) then
      bad := bad + 1
    checked := checked + 1
  IO.println s!"cases checked: {checked}, mismatches: {bad}"
  return (if bad == 0 then 0 else 1)
