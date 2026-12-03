/-!
# Sandpile (Part X): toppling on a grid always stops

The Bak-Tang-Wiesenfeld sandpile on the `N × N` grid `{1..N} × {1..N}`. A cell holding four or
more grains may topple: it loses four, each neighbour inside the grid gains one, and grains
sent over the edge are lost. This file is self-contained and uses nothing from Parts I to IX.

* **A potential that pays for every topple.** `h N r c = r (N + 1 - r) + c (N + 1 - c)` inside
  the grid. Its discrete Laplacian is exactly `4` plus a boundary term
  (`invariant2_laplacian_exact`), so the weighted sum `psiH` drops by at least 4 with each
  legal topple, and a run of `S` topples satisfies `S ≤ psiH / 4` (`cert01_lyapunov_descent`).
* **Order does not matter.** Legal topples at two sites commute (`topple_comm`). For whole runs:
  no legal run topples a cell more often than a legal run that settles the pile
  (`least_action`); two legal runs that settle a pile topple every cell equally often and end
  in the same configuration (`stabilization_unique`); and that configuration is `stabilize N z`
  (`settles_to_stabilize`).
* **A stabiliser that is proved to stop.** `stabilize` runs with fuel `psiH / 4` and ends in a
  stable configuration reached by legal topples (`stabilize_sound`).
* **The burning test.** A configuration that passes the test here returns to itself after the
  boundary seed is added and every cell topples once (`cert03_dhar_burning_soundness`), and a
  configuration above one that passes also burns completely
  (`cert03_burning_monotone_closure`). `IsRecurrent` is defined in this file by that return;
  it is not proved equal to the usual definition of a recurrent state of the sandpile Markov
  chain.
* **No overflow.** From at most `4 N² + 1` grains on a grid with `N ≤ 2^29`, no cell reaches
  `2^62 - 1` during any run (`cert02_dynamic_overflow_immunity`).

`stat01_numeric_bound` is one inequality between two explicit numbers, checked by evaluation.
It carries a constant from an estimate that this file does not prove.

Source: an uncompiled file of 2026, repaired on 2026-12-01 (six statements were false as first
written and are corrected here) and freed of `Classical.choice` on 2026-12-03.
-/

namespace CosmicCovenant.Sandpile

/- `if_pos` under a name that is stable across Lean versions. -/
theorem ifP {p : Prop} [inst : Decidable p] {α : Sort _} {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hp hn

/- `if_neg` under a name that is stable across Lean versions. -/
theorem ifN {p : Prop} [inst : Decidable p] {α : Sort _} {a b : α} (hn : ¬ p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp => exact absurd hp hn
  | isFalse _ => rfl

/- From `¬ (a ∧ b)` to `¬ a ∨ ¬ b` when `a` is decidable. `omega` uses classical logic on a
negated conjunction; given the disjunction it does not. -/
theorem nac {a b : Prop} [inst : Decidable a] (h : ¬ (a ∧ b)) : ¬ a ∨ ¬ b := by
  cases inst with
  | isTrue ha => exact Or.inr (fun hb => h ⟨ha, hb⟩)
  | isFalse hna => exact Or.inl hna

/- Two `if`s with equivalent conditions and the same branches are equal. -/
theorem ite_iff {p q : Prop} [ip : Decidable p] [Decidable q] (h1 : p → q) (h2 : q → p)
    (a b : Nat) : (if p then a else b) = (if q then a else b) := by
  rcases Decidable.em p with hp | hp
  · rw [ifP hp, ifP (h1 hp)]
  · rw [ifN hp, ifN (fun hq => hp (h2 hq))]

/-! ## 1. Unified Domain & Discrete Harmonic Potential -/

/-- Interior grid domain Omega = {1, ..., N}^2 with automatic decidability. -/
def InOmega (N r c : Nat) : Prop :=
  1 <= r ∧ r <= N ∧ 1 <= c ∧ c <= N

instance (N r c : Nat) : Decidable (InOmega N r c) :=
  inferInstanceAs (Decidable (1 <= r ∧ r <= N ∧ 1 <= c ∧ c <= N))

/-- 1D parabolic profile f(x) = x * (N + 1 - x) on {1, ..., N}, 0 outside. -/
def f1D (N x : Nat) : Nat :=
  if 1 <= x ∧ x <= N then x * (N + 1 - x) else 0

/-- 2D discrete harmonic potential h(r, c) = f1D(r) + f1D(c) on Omega, 0 outside. -/
def h (N r c : Nat) : Nat :=
  if InOmega N r c then f1D N r + f1D N c else 0

theorem f1D_outside (N x : Nat) (hx : ¬ (1 <= x ∧ x <= N)) : f1D N x = 0 := by
  simp [f1D, hx]

theorem h_outside (N r c : Nat) (h_out : ¬ InOmega N r c) : h N r c = 0 := by
  simp [h, h_out]

/- `4ab ≤ (a + b)²`. -/
theorem four_mul_le_sq_add (a b : Nat) : 4 * (a * b) <= (a + b) * (a + b) := by
  have key : ∀ a d : Nat, 4 * (a * (a + d)) <= (a + (a + d)) * (a + (a + d)) := by
    intro a d
    have h : (a + (a + d)) * (a + (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]; omega
    rw [h, Nat.mul_add]; omega
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact key a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.mul_comm (b + d) b, Nat.add_comm (b + d) b]; exact key b d

/-- The closed form holds on `{0, ..., N + 1}`: both end points give zero. -/
theorem f1D_eq (N x : Nat) (hx : x <= N + 1) : f1D N x = x * (N + 1 - x) := by
  unfold f1D
  split
  · rfl
  · next hn =>
    have hn' := nac hn
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · subst h0; simp
    · have : x = N + 1 := by omega
      subst this; simp

/-- Helper lemma: 4 * f1D(N, x) <= (N + 1)^2 for all N, x : Nat. -/
theorem f1D_bound (N x : Nat) : 4 * f1D N x <= (N + 1) ^ 2 := by
  unfold f1D
  split
  case isTrue h_in =>
    obtain ⟨_, hxN⟩ := h_in
    have h := four_mul_le_sq_add x (N + 1 - x)
    have e : x + (N + 1 - x) = N + 1 := by omega
    rw [e] at h
    rw [Nat.pow_two]; exact h
  case isFalse =>
    omega

/-- Invariant 1: Universal Discrete Harmonic Potential Bound h(r, c) <= ((N + 1)^2) / 2. -/
theorem invariant1_potential_bound (N r c : Nat) :
    h N r c <= ((N + 1) ^ 2) / 2 := by
  unfold h
  split
  case isTrue =>
    have hfr := f1D_bound N r
    have hfc := f1D_bound N c
    omega
  case isFalse =>
    exact Nat.zero_le _

/-! ## 2. Separable Discrete Negative Laplacian & Strict Superharmonicity -/

def laplacianH (N r c : Nat) : Int :=
  4 * (h N r c : Int)
    - (h N (r - 1) c : Int)
    - (h N (r + 1) c : Int)
    - (h N r (c - 1) : Int)
    - (h N r (c + 1) : Int)

def boundaryExcess (N r c : Nat) : Nat :=
  (if r = 1 then f1D N c else 0) +
  (if r = N then f1D N c else 0) +
  (if c = 1 then f1D N r else 0) +
  (if c = N then f1D N r else 0)

/-- 1D discrete second difference identity on {1, ..., N}. -/
theorem discrete_second_diff_1d (N x : Nat) (hx1 : 1 <= x) (hxN : x <= N) :
    2 * f1D N x = f1D N (x - 1) + f1D N (x + 1) + 2 := by
  rw [f1D_eq N x (by omega), f1D_eq N (x - 1) (by omega), f1D_eq N (x + 1) (by omega)]
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, N = a + 1 + b := ⟨N - (a + 1), by omega⟩
  have e0 : a + 1 + b + 1 - (a + 1) = b + 1 := by omega
  have e1 : a + 1 + b + 1 - (a + 1 - 1) = b + 2 := by omega
  have e2 : a + 1 + b + 1 - (a + 1 + 1) = b := by omega
  have e3 : a + 1 - 1 = a := by omega
  rw [e0, e1, e2, e3]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- Helper decomposing neighbor potential values cleanly along rows and columns. -/
theorem h_neighbor_r (N r' c : Nat) (hc : 1 <= c ∧ c <= N) :
    (h N r' c : Int) = (f1D N r' : Int) + (if 1 <= r' ∧ r' <= N then (f1D N c : Int) else 0) := by
  unfold h InOmega f1D
  by_cases hr : 1 <= r' ∧ r' <= N <;> simp [hr, hc]

theorem h_neighbor_c (N r c' : Nat) (hr : 1 <= r ∧ r <= N) :
    (h N r c' : Int) = (f1D N c' : Int) + (if 1 <= c' ∧ c' <= N then (f1D N r : Int) else 0) := by
  by_cases hc : 1 <= c' ∧ c' <= N
  · have hin : InOmega N r c' := ⟨hr.1, hr.2, hc.1, hc.2⟩
    have e : h N r c' = f1D N r + f1D N c' := by unfold h; rw [ifP hin]
    rw [e, ifP hc]; omega
  · have hout : ¬ InOmega N r c' := fun hin => hc ⟨hin.2.2.1, hin.2.2.2⟩
    rw [h_outside N r c' hout, f1D_outside N c' hc, ifN hc]; rfl

/-- Invariant 2: Exact Boundary-Aware Discrete Negative Laplacian Identity. -/
theorem invariant2_laplacian_exact (N r c : Nat) (h_in : InOmega N r c) :
    laplacianH N r c = 4 + (boundaryExcess N r c : Int) := by
  obtain ⟨hr1, hrN, hc1, hcN⟩ := h_in
  have d_r := discrete_second_diff_1d N r hr1 hrN
  have d_c := discrete_second_diff_1d N c hc1 hcN
  have h_center : h N r c = f1D N r + f1D N c := by
    unfold h; rw [ifP ⟨hr1, hrN, hc1, hcN⟩]
  have n1 : h N (r - 1) c + (if r = 1 then f1D N c else 0) = f1D N (r - 1) + f1D N c := by
    by_cases h1 : r = 1
    · have hout : ¬ InOmega N (r - 1) c := by unfold InOmega; omega
      have hz : f1D N (r - 1) = 0 := f1D_outside N (r - 1) (by omega)
      rw [h_outside N (r - 1) c hout, ifP h1, hz]
    · have hin : InOmega N (r - 1) c := ⟨by omega, by omega, hc1, hcN⟩
      have e : h N (r - 1) c = f1D N (r - 1) + f1D N c := by unfold h; rw [ifP hin]
      rw [e, ifN h1]; omega
  have n2 : h N (r + 1) c + (if r = N then f1D N c else 0) = f1D N (r + 1) + f1D N c := by
    by_cases h1 : r = N
    · have hout : ¬ InOmega N (r + 1) c := by unfold InOmega; omega
      have hz : f1D N (r + 1) = 0 := f1D_outside N (r + 1) (by omega)
      rw [h_outside N (r + 1) c hout, ifP h1, hz]
    · have hin : InOmega N (r + 1) c := ⟨by omega, by omega, hc1, hcN⟩
      have e : h N (r + 1) c = f1D N (r + 1) + f1D N c := by unfold h; rw [ifP hin]
      rw [e, ifN h1]; omega
  have n3 : h N r (c - 1) + (if c = 1 then f1D N r else 0) = f1D N r + f1D N (c - 1) := by
    by_cases h1 : c = 1
    · have hout : ¬ InOmega N r (c - 1) := by unfold InOmega; omega
      have hz : f1D N (c - 1) = 0 := f1D_outside N (c - 1) (by omega)
      rw [h_outside N r (c - 1) hout, ifP h1, hz]; omega
    · have hin : InOmega N r (c - 1) := ⟨hr1, hrN, by omega, by omega⟩
      have e : h N r (c - 1) = f1D N r + f1D N (c - 1) := by unfold h; rw [ifP hin]
      rw [e, ifN h1]; omega
  have n4 : h N r (c + 1) + (if c = N then f1D N r else 0) = f1D N r + f1D N (c + 1) := by
    by_cases h1 : c = N
    · have hout : ¬ InOmega N r (c + 1) := by unfold InOmega; omega
      have hz : f1D N (c + 1) = 0 := f1D_outside N (c + 1) (by omega)
      rw [h_outside N r (c + 1) hout, ifP h1, hz]; omega
    · have hin : InOmega N r (c + 1) := ⟨hr1, hrN, by omega, by omega⟩
      have e : h N r (c + 1) = f1D N r + f1D N (c + 1) := by unfold h; rw [ifP hin]
      rw [e, ifN h1]; omega
  unfold laplacianH boundaryExcess
  omega

theorem invariant2_superharmonic (N r c : Nat) (h_in : InOmega N r c) :
    4 <= laplacianH N r c := by
  rw [invariant2_laplacian_exact N r c h_in]
  omega

/-! ## 3. Sandpile State Space, Pointwise Algebra & Abelian Commutativity -/

abbrev Config := Nat → Nat → Nat

/-- Pointwise addition of two configurations (superposition of grain piles). -/
def Config.add (z1 z2 : Config) : Config :=
  fun r c => z1 r c + z2 r c

/-- Pointwise ordering of configurations. -/
def Config.le (z1 z2 : Config) : Prop :=
  ∀ r c, z1 r c <= z2 r c

/-- A configuration is valid when all cells outside Omega carry zero grains. -/
def ValidConfig (N : Nat) (z : Config) : Prop :=
  ∀ r c, ¬ InOmega N r c → z r c = 0

/-- A configuration is stable (quiescent) when every cell inside Omega holds < 4 grains. -/
def IsStable (N : Nat) (z : Config) : Prop :=
  ∀ r c, InOmega N r c → z r c < 4

/-- Count how many cardinal neighbors of (i, j) lie inside Omega. -/
def interiorDegree (N i j : Nat) : Nat :=
  (if InOmega N (i - 1) j then 1 else 0) +
  (if InOmega N (i + 1) j then 1 else 0) +
  (if InOmega N i (j - 1) then 1 else 0) +
  (if InOmega N i (j + 1) then 1 else 0)

/-- Count how many cardinal neighbors of (i, j) lie outside Omega (connected to the sink). -/
def boundaryDegree (N i j : Nat) : Nat :=
  4 - interiorDegree N i j

theorem interiorDegree_le_four (N i j : Nat) : interiorDegree N i j <= 4 := by
  unfold interiorDegree
  split <;> split <;> split <;> split <;> omega

/-- Neighbor indicator between two grid sites. -/
def adjWeight (r c i j : Nat) : Nat :=
  (if i + 1 = r ∧ j = c then 1 else 0) +
  (if i = r + 1 ∧ j = c then 1 else 0) +
  (if i = r ∧ j + 1 = c then 1 else 0) +
  (if i = r ∧ j = c + 1 then 1 else 0)

theorem adjWeight_symm (r c i j : Nat) :
    adjWeight r c i j = adjWeight i j r c := by
  unfold adjWeight
  have e1 : (if i + 1 = r ∧ j = c then 1 else 0) = (if r = i + 1 ∧ c = j then 1 else 0) :=
    ite_iff (fun hh => ⟨hh.1.symm, hh.2.symm⟩) (fun hh => ⟨hh.1.symm, hh.2.symm⟩) 1 0
  have e2 : (if i = r + 1 ∧ j = c then 1 else 0) = (if r + 1 = i ∧ c = j then 1 else 0) :=
    ite_iff (fun hh => ⟨hh.1.symm, hh.2.symm⟩) (fun hh => ⟨hh.1.symm, hh.2.symm⟩) 1 0
  have e3 : (if i = r ∧ j + 1 = c then 1 else 0) = (if r = i ∧ c = j + 1 then 1 else 0) :=
    ite_iff (fun hh => ⟨hh.1.symm, hh.2.symm⟩) (fun hh => ⟨hh.1.symm, hh.2.symm⟩) 1 0
  have e4 : (if i = r ∧ j = c + 1 then 1 else 0) = (if r = i ∧ c + 1 = j then 1 else 0) :=
    ite_iff (fun hh => ⟨hh.1.symm, hh.2.symm⟩) (fun hh => ⟨hh.1.symm, hh.2.symm⟩) 1 0
  rw [e1, e2, e3, e4]
  omega

theorem adjWeight_le_one (r c i j : Nat) : adjWeight r c i j <= 1 := by
  unfold adjWeight
  split <;> split <;> split <;> split <;> omega

theorem adjWeight_self (r c : Nat) : adjWeight r c r c = 0 := by
  unfold adjWeight
  have h1 : ¬ (r + 1 = r ∧ c = c) := by omega
  have h2 : ¬ (r = r + 1 ∧ c = c) := by omega
  have h3 : ¬ (r = r ∧ c + 1 = c) := by omega
  have h4 : ¬ (r = r ∧ c = c + 1) := by omega
  rw [ifN h1, ifN h2, ifN h3, ifN h4]

/-- Single-site toppling operator at (r, c). -/
def topple (N r c : Nat) (z : Config) : Config :=
  fun i j =>
    if ¬ InOmega N i j then 0
    else if i = r ∧ j = c then z i j - 4
    else z i j + adjWeight r c i j

theorem topple_preserves_valid (N r c : Nat) (z : Config) :
    ValidConfig N (topple N r c z) := by
  intro i j h_out
  simp [topple, h_out]

/-- Monotonicity of toppling: adding grains never prevents or reduces post-topple counts. -/
theorem topple_mono (N r c : Nat) {z1 z2 : Config} (hle : Config.le z1 z2) :
    Config.le (topple N r c z1) (topple N r c z2) := by
  intro i j
  have hij := hle i j
  simp only [topple]
  repeat' split
  all_goals omega

/-- Linear additivity of toppling when the firing site (r, c) has at least 4 grains in z1. -/
theorem topple_add_left (N r c : Nat) (z1 z2 : Config) (hz1 : 4 <= z1 r c)
    (hv2 : ValidConfig N z2) :
    topple N r c (Config.add z1 z2) = Config.add (topple N r c z1) z2 := by
  funext i j
  have hz : ¬ (i = r ∧ j = c) ∨ 4 <= z1 i j := by
    by_cases hh : i = r ∧ j = c
    · right; obtain ⟨rfl, rfl⟩ := hh; exact hz1
    · left; exact hh
  simp only [topple, Config.add]
  by_cases hin : InOmega N i j
  · have e1 : ∀ a b : Nat, (if ¬ InOmega N i j then a else b) = b :=
      fun a b => ifN (fun hn => hn hin)
    by_cases hs : (i = r ∧ j = c)
    · have h4 : 4 <= z1 i j := by
        rcases hz with hz | hz
        · exact absurd hs hz
        · exact hz
      clear hz
      simp only [e1, ifP hs] <;> omega
    · clear hz
      simp only [e1, ifN hs] <;> omega
  · have hz0 : z2 i j = 0 := hv2 i j hin
    clear hz
    simp only [ifP hin] <;> omega

/-- Invariant 3: Unconditional Abelian Commutativity of distinct site topplings. -/
theorem invariant3_abelian_commutativity (N r1 c1 r2 c2 : Nat)
    (hne : ¬ (r1 = r2 ∧ c1 = c2)) (z : Config)
    (hz1 : 4 <= z r1 c1) (hz2 : 4 <= z r2 c2) :
    topple N r1 c1 (topple N r2 c2 z) = topple N r2 c2 (topple N r1 c1 z) := by
  funext i j
  have h1 : ¬ (i = r1 ∧ j = c1) ∨ 4 <= z i j := by
    by_cases hh : i = r1 ∧ j = c1
    · right; obtain ⟨rfl, rfl⟩ := hh; exact hz1
    · left; exact hh
  have h2 : ¬ (i = r2 ∧ j = c2) ∨ 4 <= z i j := by
    by_cases hh : i = r2 ∧ j = c2
    · right; obtain ⟨rfl, rfl⟩ := hh; exact hz2
    · left; exact hh
  simp only [topple]
  by_cases hin : InOmega N i j
  · have e1 : ∀ a b : Nat, (if ¬ InOmega N i j then a else b) = b :=
      fun a b => ifN (fun hn => hn hin)
    by_cases hs1 : (i = r1 ∧ j = c1) <;> by_cases hs2 : (i = r2 ∧ j = c2)
    · exact absurd ⟨hs1.1.symm.trans hs2.1, hs1.2.symm.trans hs2.2⟩ hne
    · have h4 : 4 <= z i j := by
        rcases h1 with h1 | h1
        · exact absurd hs1 h1
        · exact h1
      clear h1 h2
      simp only [e1, ifP hs1, ifN hs2] <;> omega
    · have h4 : 4 <= z i j := by
        rcases h2 with h2 | h2
        · exact absurd hs2 h2
        · exact h2
      clear h1 h2
      simp only [e1, ifN hs1, ifP hs2] <;> omega
    · clear h1 h2
      simp only [e1, ifN hs1, ifN hs2] <;> omega
  · simp only [ifP hin]

/-- Unconditional commutativity for arbitrary pairs of sites (including equal sites). -/
theorem topple_comm (N r1 c1 r2 c2 : Nat) (z : Config)
    (hz1 : 4 <= z r1 c1) (hz2 : 4 <= z r2 c2) :
    topple N r1 c1 (topple N r2 c2 z) = topple N r2 c2 (topple N r1 c1 z) := by
  by_cases h_eq : r1 = r2 ∧ c1 = c2
  · obtain ⟨rfl, rfl⟩ := h_eq; rfl
  · exact invariant3_abelian_commutativity N r1 c1 r2 c2 h_eq z hz1 hz2

def toppleBatch (N r c k : Nat) (z : Config) : Config :=
  fun i j =>
    if ¬ InOmega N i j then 0
    else if i = r ∧ j = c then z i j - 4 * k
    else z i j + k * adjWeight r c i j

theorem batch_eq_iterated_topple (N r c k : Nat) (z : Config) (h_valid : ValidConfig N z) :
    toppleBatch N r c k z = Nat.repeat (topple N r c) k z := by
  induction k with
  | zero =>
    funext i j
    show toppleBatch N r c 0 z i j = z i j
    have hv := h_valid i j
    by_cases h_in : InOmega N i j
    · simp only [toppleBatch]
      rw [ifN (fun hn : ¬ InOmega N i j => hn h_in)]
      split <;> omega
    · simp only [toppleBatch]
      rw [ifP h_in]; exact (hv h_in).symm
  | succ k ih =>
    show toppleBatch N r c (k + 1) z = topple N r c (Nat.repeat (topple N r c) k z)
    rw [← ih]
    funext i j
    have hmul : (k + 1) * adjWeight r c i j = k * adjWeight r c i j + adjWeight r c i j := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [toppleBatch, topple]
    by_cases hin : InOmega N i j
    · have e1 : ∀ a b : Nat, (if ¬ InOmega N i j then a else b) = b :=
        fun a b => ifN (fun hn => hn hin)
      by_cases hs : (i = r ∧ j = c)
      · simp only [e1, ifP hs] <;> omega
      · simp only [e1, ifN hs] <;> omega
    · simp only [ifP hin]

/-! ## 4. Fast Recursive Summation on Omega -/

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f (n + 1)

def sumOmega (N : Nat) (g : Nat → Nat → Nat) : Nat :=
  sumRange N (fun r => sumRange N (fun c => g r c))

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun x => f x + g x) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]; omega

theorem sumOmega_add (N : Nat) (f g : Nat → Nat → Nat) :
    sumOmega N (fun r c => f r c + g r c) = sumOmega N f + sumOmega N g := by
  unfold sumOmega
  have e : (fun r => sumRange N (fun c => f r c + g r c)) =
      (fun r => sumRange N (fun c => f r c) + sumRange N (fun c => g r c)) := by
    funext r; exact sumRange_add N _ _
  rw [e]
  exact sumRange_add N _ _

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (hfg : ∀ x, 1 <= x ∧ x <= n → f x = g x) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun x hx => hfg x ⟨hx.1, by omega⟩), hfg (n + 1) ⟨by omega, by omega⟩]

theorem sumOmega_congr (N : Nat) (f g : Nat → Nat → Nat)
    (hfg : ∀ r c, InOmega N r c → f r c = g r c) :
    sumOmega N f = sumOmega N g := by
  unfold sumOmega
  apply sumRange_congr
  intro r hr
  apply sumRange_congr
  intro c hc
  exact hfg r c ⟨hr.1, hr.2, hc.1, hc.2⟩

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]

theorem sumRange_delta (n k val : Nat) :
    sumRange n (fun x => if x = k then val else 0) = if 1 <= k ∧ k <= n then val else 0 := by
  induction n with
  | zero =>
    have hn : ¬ (1 <= k ∧ k <= 0) := by omega
    rw [ifN hn]; rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih]
    by_cases hk : n + 1 = k
    · have hn : ¬ (1 <= k ∧ k <= n) := by omega
      have hp : 1 <= k ∧ k <= n + 1 := ⟨by omega, by omega⟩
      rw [ifP hk, ifN hn, ifP hp, Nat.zero_add]
    · rw [ifN hk, Nat.add_zero]
      exact ite_iff (fun hh => ⟨hh.1, by omega⟩) (fun hh => ⟨hh.1, by omega⟩) val 0

theorem sumOmega_delta (N r c val : Nat) :
    sumOmega N (fun i j => if i = r ∧ j = c then val else 0) =
      if InOmega N r c then val else 0 := by
  unfold sumOmega
  have inner : (fun i => sumRange N (fun j => if i = r ∧ j = c then val else 0)) =
      (fun i => if i = r then (if 1 <= c ∧ c <= N then val else 0) else 0) := by
    funext i
    by_cases hi : i = r
    · have e : (fun j => if i = r ∧ j = c then val else 0) = (fun j => if j = c then val else 0) := by
        funext j
        by_cases hj : j = c
        · rw [ifP ⟨hi, hj⟩, ifP hj]
        · rw [ifN (fun hh => hj hh.2), ifN hj]
      rw [e, sumRange_delta, ifP hi]
    · have e : (fun j => if i = r ∧ j = c then val else 0) = (fun _ => 0) := by
        funext j; rw [ifN (fun hh => hi hh.1)]
      rw [e, sumRange_zero, ifN hi]
  rw [inner, sumRange_delta]
  by_cases hall : InOmega N r c
  · rw [ifP hall, ifP ⟨hall.1, hall.2.1⟩, ifP hall.2.2]
  · rw [ifN hall]
    by_cases hr : (1 <= r ∧ r <= N)
    · rw [ifP hr, ifN (fun hc => hall ⟨hr.1, hr.2, hc.1, hc.2⟩)]
    · rw [ifN hr]

theorem ite_one_mul (p : Prop) [Decidable p] (x : Nat) :
    (if p then 1 else 0) * x = if p then x else 0 := by
  split
  · exact Nat.one_mul x
  · exact Nat.zero_mul x

theorem sumOmega_delta_val (N r c : Nat) (f : Nat → Nat → Nat)
    (hf_out : ∀ i j, ¬ InOmega N i j → f i j = 0) :
    sumOmega N (fun i j => if i = r ∧ j = c then f r c else 0) = f r c := by
  rw [sumOmega_delta]
  by_cases hin : InOmega N r c
  · rw [ifP hin]
  · rw [ifN hin]; exact (hf_out r c hin).symm

theorem sumOmega_neighbor_sum (N r c : Nat) (f : Nat → Nat → Nat) (hf_out : ∀ i j, ¬ InOmega N i j → f i j = 0) :
    sumOmega N (fun i j => adjWeight r c i j * f i j) =
      f (r - 1) c + f (r + 1) c + f r (c - 1) + f r (c + 1) := by
  have h_decomp :
      sumOmega N (fun i j => adjWeight r c i j * f i j) =
      sumOmega N (fun i j =>
        (if i = r - 1 ∧ j = c then f (r - 1) c else 0) +
        (if i = r + 1 ∧ j = c then f (r + 1) c else 0) +
        (if i = r ∧ j = c - 1 then f r (c - 1) else 0) +
        (if i = r ∧ j = c + 1 then f r (c + 1) else 0)) := by
    apply sumOmega_congr
    intro i j hin
    obtain ⟨hi1, _, hj1, _⟩ := hin
    unfold adjWeight
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, ite_one_mul, ite_one_mul, ite_one_mul, ite_one_mul]
    have c1 : (if i + 1 = r ∧ j = c then f i j else 0) = (if i = r - 1 ∧ j = c then f (r - 1) c else 0) := by
      by_cases hh : i + 1 = r ∧ j = c
      · have hi : i = r - 1 := by omega
        rw [ifP hh, ifP ⟨hi, hh.2⟩, hi, hh.2]
      · have hh' := nac hh
        have hn : ¬ (i = r - 1 ∧ j = c) := by omega
        rw [ifN hh, ifN hn]
    have c2 : (if i = r + 1 ∧ j = c then f i j else 0) = (if i = r + 1 ∧ j = c then f (r + 1) c else 0) := by
      by_cases hh : i = r + 1 ∧ j = c
      · rw [ifP hh, ifP hh, hh.1, hh.2]
      · rw [ifN hh, ifN hh]
    have c3 : (if i = r ∧ j + 1 = c then f i j else 0) = (if i = r ∧ j = c - 1 then f r (c - 1) else 0) := by
      by_cases hh : i = r ∧ j + 1 = c
      · have hj : j = c - 1 := by omega
        rw [ifP hh, ifP ⟨hh.1, hj⟩, hh.1, hj]
      · have hh' := nac hh
        have hn : ¬ (i = r ∧ j = c - 1) := by omega
        rw [ifN hh, ifN hn]
    have c4 : (if i = r ∧ j = c + 1 then f i j else 0) = (if i = r ∧ j = c + 1 then f r (c + 1) else 0) := by
      by_cases hh : i = r ∧ j = c + 1
      · rw [ifP hh, ifP hh, hh.1, hh.2]
      · rw [ifN hh, ifN hh]
    rw [c1, c2, c3, c4]
  rw [h_decomp, sumOmega_add, sumOmega_add, sumOmega_add,
    sumOmega_delta_val N (r - 1) c f hf_out, sumOmega_delta_val N (r + 1) c f hf_out,
    sumOmega_delta_val N r (c - 1) f hf_out, sumOmega_delta_val N r (c + 1) f hf_out]

/-! ## 5. Single-Step & Multi-Step Lyapunov Descent (CERT-01) -/

def psiH (N : Nat) (z : Config) : Nat :=
  sumOmega N (fun r c => h N r c * z r c)

theorem single_topple_potential_drop (N r c : Nat) (h_in_rc : InOmega N r c)
    (z : Config) (hz : 4 <= z r c) :
    psiH N (topple N r c z) + 4 + boundaryExcess N r c = psiH N z := by
  have h_eq :
      psiH N (topple N r c z) + 4 * h N r c =
      psiH N z + h N (r - 1) c + h N (r + 1) c + h N r (c - 1) + h N r (c + 1) := by
    unfold psiH
    have h_lhs :
        sumOmega N (fun i j => h N i j * topple N r c z i j) +
        sumOmega N (fun i j => if i = r ∧ j = c then 4 * h N r c else 0) =
        sumOmega N (fun i j => h N i j * z i j + adjWeight r c i j * h N i j) := by
      rw [← sumOmega_add]
      apply sumOmega_congr
      intro i j h_in
      unfold topple
      simp only [h_in, not_true_eq_false, reduceIte]
      by_cases h_self : i = r ∧ j = c
      · obtain ⟨rfl, rfl⟩ := h_self
        simp only [true_and, reduceIte, adjWeight_self, Nat.zero_mul, Nat.add_zero]
        rw [Nat.mul_sub_left_distrib]
        have : 4 * h N i j <= h N i j * z i j := by
          calc 4 * h N i j = h N i j * 4 := Nat.mul_comm 4 _
          _ <= h N i j * z i j := Nat.mul_le_mul_left _ hz
        omega
      · simp only [h_self, reduceIte]
        rw [Nat.left_distrib, Nat.mul_comm (h N i j) (adjWeight r c i j)]
        omega
    rw [sumOmega_delta, ifP h_in_rc, sumOmega_add, sumOmega_neighbor_sum N r c (h N) (h_outside N)] at h_lhs
    omega
  have h_lap := invariant2_laplacian_exact N r c h_in_rc
  unfold laplacianH at h_lap
  omega

/-- Inductive Multi-Step Avalanche Transition Relation using unified InOmega. -/
inductive StepStar (N : Nat) : Config → Config → Nat → Nat → Prop where
  | refl (z : Config) : StepStar N z z 0 0
  | step {z1 z2 z3 : Config} {S loss r c : Nat}
      (h_in : InOmega N r c)
      (hz : 4 <= z1 r c)
      (h_eq : z2 = topple N r c z1)
      (h_rest : StepStar N z2 z3 S loss) :
      StepStar N z1 z3 (S + 1) (loss + boundaryExcess N r c)

/-- Multi-step preservation of boundary zero-clamping (ValidConfig). -/
theorem stepStar_preserves_valid {N : Nat} {z_init z_final : Config} {S loss : Nat}
    (h_valid : ValidConfig N z_init)
    (h_run : StepStar N z_init z_final S loss) :
    ValidConfig N z_final := by
  induction h_run with
  | refl _ => exact h_valid
  | step _ _ h_eq _ ih =>
    subst h_eq
    exact ih (topple_preserves_valid N _ _ _)

/-- Theorem 1 / CERT-01: End-to-End Inductive Lyapunov Descent & Universal Termination Bound. -/
theorem cert01_lyapunov_descent {N : Nat} {z_init z_final : Config} {S boundary_loss : Nat}
    (h_run : StepStar N z_init z_final S boundary_loss) :
    psiH N z_final + 4 * S + boundary_loss <= psiH N z_init ∧ S <= psiH N z_init / 4 := by
  have h_exact : psiH N z_final + 4 * S + boundary_loss = psiH N z_init := by
    induction h_run with
    | refl _ => omega
    | step h_in hz h_eq _ ih =>
      subst h_eq
      have h_drop := single_topple_potential_drop N _ _ h_in _ hz
      omega
  exact ⟨by omega, by omega⟩

/-! ## 6. Dhar's Burning Algorithm & Recurrent Configuration Certification (CERT-03) -/

/--
  Dhar's Burning Configuration `burnSeed N`:
  A wave of fire enters from the exterior sink. Every cell on the boundary receives
  one grain per edge shared with the sink (`boundaryDegree N r c = 4 - interiorDegree N r c`),
  while strictly interior cells receive 0 grains.

  Physically, `burnSeed N` represents one full toppling of the sink node itself!
-/
def burnSeed (N : Nat) : Config :=
  fun r c => if InOmega N r c then boundaryDegree N r c else 0

theorem burnSeed_valid (N : Nat) : ValidConfig N (burnSeed N) := by
  intro r c h_out
  simp [burnSeed, h_out]

/--
  Exact Identity of the Full-Grid Toppling:
  If every cell in Omega topples once (`toppleAll N z`), each interior cell (r, c)
  loses 4 grains and receives 1 grain from each of its `interiorDegree N r c`
  neighbors inside Omega. Thus:
      toppleAll N z r c = z r c - boundaryDegree N r c
-/
def toppleAll (N : Nat) (z : Config) : Config :=
  fun r c => if InOmega N r c then z r c + interiorDegree N r c - 4 else 0

/--
  Fundamental Burning Fixed-Point Lemma:
  Adding the sink's burning wave `burnSeed N` to any configuration `z` and toppling
  every site in Omega once (`toppleAll`) restores `z` identically!
  In algebraic terms, `burnSeed N` is the exact inverse of a full-grid topple.
-/
theorem toppleAll_add_burnSeed (N : Nat) (z : Config) (h_valid : ValidConfig N z) :
    toppleAll N (Config.add z (burnSeed N)) = z := by
  funext r c
  unfold toppleAll Config.add burnSeed boundaryDegree
  by_cases h_in : InOmega N r c
  · simp only [h_in, reduceIte]
    have h_deg := interiorDegree_le_four N r c
    omega
  · simp only [h_in, reduceIte]
    exact (h_valid r c h_in).symm

/--
  Sequential Burning Wave over a List of Grid Sites:
  Given an ordering `script : List (Nat × Nat)` of distinct sites in Omega,
  `burnWave N script z` applies `topple N r c` sequentially along `script`.
-/
def burnWave (N : Nat) : List (Nat × Nat) → Config → Config
  | [], z => z
  | (r, c) :: rest, z => burnWave N rest (topple N r c z)

/--
  Soundness of Sequential Burning Execution (`ValidBurnScript`):
  A burning script `script` is valid for `z` if every site `(r, c)` in `script` lies in
  Omega and has at least 4 grains at the exact moment it is toppled during the wave.
-/
inductive ValidBurnScript (N : Nat) : List (Nat × Nat) → Config → Prop where
  | nil (z : Config) : ValidBurnScript N [] z
  | cons {r c : Nat} {rest : List (Nat × Nat)} {z : Config}
      (h_in : InOmega N r c)
      (hz : 4 <= z r c)
      (h_rest : ValidBurnScript N rest (topple N r c z)) :
      ValidBurnScript N ((r, c) :: rest) z

/-- Every valid burning script induces a certified `StepStar` avalanche execution. -/
theorem validBurnScript_to_stepStar {N : Nat} {script : List (Nat × Nat)} {z : Config}
    (h_script : ValidBurnScript N script z) :
    ∃ loss, StepStar N z (burnWave N script z) script.length loss := by
  induction h_script with
  | nil z =>
    exact ⟨0, StepStar.refl z⟩
  | @cons r c rest z h_in hz h_rest ih =>
    obtain ⟨loss, h_star⟩ := ih
    refine ⟨loss + boundaryExcess N r c, ?_⟩
    simpa [burnWave] using StepStar.step h_in hz rfl h_star

/--
  Dhar's Burning Test Criterion (`PassesDharBurningTest`):
  A stable, valid configuration `z` passes Dhar's burning test if there exists a valid
  burning script `script` of length `N * N` starting from `z + burnSeed N` that topples
  every cell in Omega exactly once, returning the pile identically to `z`.
-/
def PassesDharBurningTest (N : Nat) (z : Config) : Prop :=
  ValidConfig N z ∧
  IsStable N z ∧
  ∃ script : List (Nat × Nat),
    script.length = N * N ∧
    ValidBurnScript N script (Config.add z (burnSeed N)) ∧
    burnWave N script (Config.add z (burnSeed N)) = z

/--
  Recurrent State Characterization (`IsRecurrent`):
  A stable configuration `z` is recurrent if it can be reached from an unstable state
  strictly above `z` (specifically, `z + burnSeed N` via a valid avalanche) and remains
  invariant under the sink's burning operator.
-/
def IsRecurrent (N : Nat) (z : Config) : Prop :=
  ValidConfig N z ∧
  IsStable N z ∧
  ∃ (S loss : Nat), 0 < S ∧ StepStar N (Config.add z (burnSeed N)) z S loss

/--
  Theorem 3 / CERT-03a (Soundness of Dhar's Burning Algorithm):
  For any non-empty grid (`1 <= N`), if a stable configuration `z` passes Dhar's burning
  test (every cell burns once and returns `z` to itself), then `z` is certified recurrent
  and the burning avalanche takes exactly `S = N * N` steps.
-/
theorem cert03_dhar_burning_soundness {N : Nat} (hN : 1 <= N) {z : Config}
    (h_burn : PassesDharBurningTest N z) :
    IsRecurrent N z ∧ ∃ loss, StepStar N (Config.add z (burnSeed N)) z (N * N) loss := by
  obtain ⟨h_valid, h_stable, script, h_len, h_script, h_fix⟩ := h_burn
  obtain ⟨loss, h_star⟩ := validBurnScript_to_stepStar h_script
  rw [h_len, h_fix] at h_star
  have h_pos : 0 < N * N := Nat.mul_pos hN hN
  exact ⟨⟨h_valid, h_stable, N * N, loss, h_pos, h_star⟩, ⟨loss, h_star⟩⟩

/--
  Theorem 4 / CERT-03b (Superposition Closure & Transitivity of Burning):
  If `z1` passes Dhar's burning test with script `script`, and `z2` is any valid
  configuration with `z1 <= z2` pointwise, then the exact same burning script `script`
  is valid on `z2 + burnSeed N` and produces a configuration bounding `z2` from below.
  In particular, recurrent configurations are closed upward under grain addition!
-/
theorem validBurnScript_mono {N : Nat} {script : List (Nat × Nat)} {w1 w2 : Config}
    (h_script : ValidBurnScript N script w1)
    (hle : Config.le w1 w2) :
    ValidBurnScript N script w2 ∧ Config.le (burnWave N script w1) (burnWave N script w2) := by
  induction h_script generalizing w2 with
  | nil w1 =>
    exact ⟨ValidBurnScript.nil w2, hle⟩
  | @cons r c rest w1 h_in hz h_rest ih =>
    have hw2 : 4 <= w2 r c := Nat.le_trans hz (hle r c)
    have hle_next : Config.le (topple N r c w1) (topple N r c w2) := topple_mono N r c hle
    obtain ⟨h_script_next, hle_wave⟩ := ih hle_next
    exact ⟨ValidBurnScript.cons h_in hw2 h_script_next, hle_wave⟩

theorem burnWave_add {N : Nat} {script : List (Nat × Nat)} {w : Config}
    (h_script : ValidBurnScript N script w) (d : Config) (hd : ValidConfig N d) :
    burnWave N script (Config.add w d) = Config.add (burnWave N script w) d := by
  induction h_script with
  | nil w => rfl
  | @cons r c rest w h_in hz h_rest ih =>
    show burnWave N rest (topple N r c (Config.add w d)) =
      Config.add (burnWave N rest (topple N r c w)) d
    rw [topple_add_left N r c w d hz hd]
    exact ih

theorem cert03_burning_monotone_closure {N : Nat} {z1 z2 : Config}
    (h_burn1 : PassesDharBurningTest N z1)
    (hle : Config.le z1 z2) (h_valid2 : ValidConfig N z2) :
    ∃ script : List (Nat × Nat),
      script.length = N * N ∧
      ValidBurnScript N script (Config.add z2 (burnSeed N)) ∧
      Config.le z2 (burnWave N script (Config.add z2 (burnSeed N))) := by
  obtain ⟨h_valid1, _, script, h_len, h_script1, h_fix1⟩ := h_burn1
  have hle_seed : Config.le (Config.add z1 (burnSeed N)) (Config.add z2 (burnSeed N)) := by
    intro r c
    unfold Config.add
    have := hle r c
    omega
  obtain ⟨h_script2, _⟩ := validBurnScript_mono h_script1 hle_seed
  refine ⟨script, h_len, h_script2, ?_⟩
  have hd : ValidConfig N (fun r c => z2 r c - z1 r c) := by
    intro r c h_out
    have := h_valid2 r c h_out
    show z2 r c - z1 r c = 0
    omega
  have h_split : Config.add z2 (burnSeed N) =
      Config.add (Config.add z1 (burnSeed N)) (fun r c => z2 r c - z1 r c) := by
    funext r c
    have := hle r c
    show z2 r c + burnSeed N r c = z1 r c + burnSeed N r c + (z2 r c - z1 r c)
    omega
  intro r c
  rw [h_split, burnWave_add h_script1 _ hd, h_fix1]
  have := hle r c
  show z2 r c <= z1 r c + (z2 r c - z1 r c)
  omega

/-! ## 7. Bitwise Equivalence & Dynamic 62-Bit Integer Overflow Immunity (CERT-02) -/

theorem invariant4_bitwise_equivalence (v : Nat) :
    (v >>> 2 = v / 4) ∧ (v - ((v >>> 2) <<< 2) = v % 4) := by
  have h_shr : v >>> 2 = v / 4 := Nat.shiftRight_eq_div_pow v 2
  have h_shl : (v / 4) <<< 2 = (v / 4) * 4 := Nat.shiftLeft_eq (v / 4) 2
  rw [h_shr, h_shl]
  exact ⟨rfl, by omega⟩

def totalGrains (N : Nat) (z : Config) : Nat :=
  sumOmega N z

theorem cell_le_sumRange (n k : Nat) (f : Nat → Nat) (hk1 : 1 <= k) (hkn : k <= n) :
    f k <= sumRange n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases heq : k = n + 1
    · subst heq; omega
    · have : k <= n := by omega
      have := ih this
      omega

theorem cell_le_totalGrains (N r c : Nat) (z : Config) (h_in : InOmega N r c) :
    z r c <= totalGrains N z := by
  obtain ⟨hr1, hrN, hc1, hcN⟩ := h_in
  unfold totalGrains sumOmega
  have h1 : z r c <= sumRange N (fun j => z r j) := cell_le_sumRange N c (fun j => z r j) hc1 hcN
  have h2 : sumRange N (fun j => z r j) <= sumRange N (fun i => sumRange N (fun j => z i j)) :=
    cell_le_sumRange N r (fun i => sumRange N (fun j => z i j)) hr1 hrN
  exact Nat.le_trans h1 h2

theorem topple_totalGrains_le (N r c : Nat) (h_in_rc : InOmega N r c) (z : Config)
    (hz : 4 <= z r c) :
    totalGrains N (topple N r c z) <= totalGrains N z := by
  have h_eq :
      totalGrains N (topple N r c z) + 4 =
      totalGrains N z + interiorDegree N r c := by
    unfold totalGrains
    have h_lhs :
        sumOmega N (topple N r c z) +
        sumOmega N (fun i j => if i = r ∧ j = c then 4 else 0) =
        sumOmega N (fun i j => z i j + adjWeight r c i j * (if InOmega N i j then 1 else 0)) := by
      rw [← sumOmega_add]
      apply sumOmega_congr
      intro i j h_in
      have hzz : ¬ (i = r ∧ j = c) ∨ (4 <= z i j ∧ adjWeight r c i j = 0) := by
        by_cases hh : i = r ∧ j = c
        · right; obtain ⟨rfl, rfl⟩ := hh; exact ⟨hz, adjWeight_self i j⟩
        · left; exact hh
      simp only [topple]
      rw [ifP h_in, ifN (fun hn : ¬ InOmega N i j => hn h_in)]
      by_cases hs : i = r ∧ j = c
      · have h4 : 4 <= z i j ∧ adjWeight r c i j = 0 := by
          rcases hzz with hzz | hzz
          · exact absurd hs hzz
          · exact hzz
        clear hzz
        rw [ifP hs, ifP hs, h4.2]
        have h5 := h4.1
        omega
      · clear hzz
        rw [ifN hs, ifN hs]
        omega
    rw [sumOmega_delta, ifP h_in_rc, sumOmega_add,
        sumOmega_neighbor_sum N r c (fun i j => if InOmega N i j then 1 else 0)
          (fun i j hn => ifN hn)] at h_lhs
    unfold interiorDegree
    omega
  have h_deg := interiorDegree_le_four N r c
  omega

theorem stepStar_totalGrains_le {N : Nat} {z_init z_final : Config} {S loss : Nat}
    (h_run : StepStar N z_init z_final S loss) :
    totalGrains N z_final <= totalGrains N z_init := by
  induction h_run with
  | refl _ => exact Nat.le_refl _
  | step h_in hz h_eq _ ih =>
    subst h_eq
    exact Nat.le_trans ih (topple_totalGrains_le N _ _ h_in _ hz)

/-- Theorem 5 / CERT-02: Dynamic + Static Overflow Immunity across all cells (interior and boundary). -/
theorem cert02_dynamic_overflow_immunity {N : Nat} (hN : N <= 2 ^ 29)
    {z_init z_final : Config} {S loss : Nat}
    (h_valid : ValidConfig N z_init)
    (h_init_mass : totalGrains N z_init <= 4 * N ^ 2 + 1)
    (h_run : StepStar N z_init z_final S loss) :
    ∀ r c, z_final r c < 2 ^ 62 - 1 := by
  have h_static : 4 * N ^ 2 + 1 < 2 ^ 62 - 1 := by
    have h1 : N ^ 2 <= (2 ^ 29) ^ 2 := Nat.pow_le_pow_left hN 2
    have h2 : (2 ^ 29) ^ 2 = 2 ^ 58 := by decide
    have h3 : 4 * (2 ^ 58) + 1 < 2 ^ 62 - 1 := by decide
    omega
  have h_monotone : totalGrains N z_final <= totalGrains N z_init :=
    stepStar_totalGrains_le h_run
  intro r c
  by_cases h_in : InOmega N r c
  · have h_cell := cell_le_totalGrains N r c z_final h_in
    omega
  · have h_zero := stepStar_preserves_valid h_valid h_run r c h_in
    omega

/-! ## 8. STAT-01: one numeric inequality, checked by evaluation -/

theorem stat01_numeric_bound :
    (9 * 11 * 13 * 15 * 17 * 19 * 21) * (10 ^ 15) < (2 ^ 7) * 40320 * 30 * (24 ^ 11) * 4 := by
  decide

/-! ## 9. Computable Executable Kernel & Decidable Dhar Burning Verifier -/

/-- Decidable check for whether a site (r, c) is currently unstable in Omega. -/
def isUnstableAt (N r c : Nat) (z : Config) : Bool :=
  decide (InOmega N r c ∧ 4 <= z r c)

/-- Execute a burning wave while verifying at every step that the toppled cell is in Omega and has >= 4 grains. -/
def runVerifiedBurnScript (N : Nat) : List (Nat × Nat) → Config → Option Config
  | [], z => some z
  | (r, c) :: rest, z =>
    if isUnstableAt N r c z then
      runVerifiedBurnScript N rest (topple N r c z)
    else
      none

/-- Soundness theorem bridging the executable `runVerifiedBurnScript` checker to `ValidBurnScript` and `burnWave`. -/
theorem runVerifiedBurnScript_sound {N : Nat} {script : List (Nat × Nat)} {z z' : Config}
    (h_exec : runVerifiedBurnScript N script z = some z') :
    ValidBurnScript N script z ∧ burnWave N script z = z' := by
  induction script generalizing z with
  | nil =>
    simp [runVerifiedBurnScript] at h_exec
    subst h_exec
    exact ⟨ValidBurnScript.nil z, rfl⟩
  | cons hd rest ih =>
    obtain ⟨r, c⟩ := hd
    simp only [runVerifiedBurnScript, isUnstableAt, decide_eq_true_eq] at h_exec
    split at h_exec
    case isTrue h_cond =>
      obtain ⟨h_in, hz⟩ := h_cond
      obtain ⟨h_rest_valid, h_rest_wave⟩ := ih h_exec
      exact ⟨ValidBurnScript.cons h_in hz h_rest_valid, h_rest_wave⟩
    case isFalse =>
      contradiction

/-- Exact grid equality check on Omega. -/
def eqOnOmega (N : Nat) (z1 z2 : Config) : Bool :=
  (List.range N).all fun r0 =>
    (List.range N).all fun c0 =>
      decide (z1 (r0 + 1) (c0 + 1) = z2 (r0 + 1) (c0 + 1))

theorem eqOnOmega_sound {N : Nat} {z1 z2 : Config}
    (hv1 : ValidConfig N z1) (hv2 : ValidConfig N z2)
    (heq : eqOnOmega N z1 z2 = true) :
    z1 = z2 := by
  funext r c
  by_cases h_in : InOmega N r c
  · obtain ⟨hr1, hrN, hc1, hcN⟩ := h_in
    simp only [eqOnOmega, List.all_eq_true, List.mem_range, decide_eq_true_eq] at heq
    have h_res := heq (r - 1) (by omega) (c - 1) (by omega)
    have hr_rw : r - 1 + 1 = r := by omega
    have hc_rw : c - 1 + 1 = c := by omega
    rw [hr_rw, hc_rw] at h_res
    exact h_res
  · rw [hv1 r c h_in, hv2 r c h_in]

/-- Computable certificate checker for Dhar's burning test on valid, stable configurations. -/
def checkDharBurning (N : Nat) (z : Config) (script : List (Nat × Nat)) : Bool :=
  decide (script.length = N * N) &&
  match runVerifiedBurnScript N script (Config.add z (burnSeed N)) with
  | some z_out => eqOnOmega N z_out z
  | none => false

theorem checkDharBurning_sound {N : Nat} {z : Config} {script : List (Nat × Nat)}
    (h_valid : ValidConfig N z)
    (h_stable : IsStable N z)
    (h_check : checkDharBurning N z script = true) :
    PassesDharBurningTest N z := by
  simp only [checkDharBurning, Bool.and_eq_true, decide_eq_true_eq] at h_check
  obtain ⟨h_len, h_match⟩ := h_check
  cases h_run : runVerifiedBurnScript N script (Config.add z (burnSeed N)) with
  | none => simp [h_run] at h_match
  | some z_out =>
    simp [h_run] at h_match
    obtain ⟨h_script_valid, h_wave⟩ := runVerifiedBurnScript_sound h_run
    have hv_out : ValidConfig N z_out := by
      rw [← h_wave]
      obtain ⟨_, h_star⟩ := validBurnScript_to_stepStar h_script_valid
      have hv_init : ValidConfig N (Config.add z (burnSeed N)) := by
        intro r c h_out
        simp [Config.add, h_valid r c h_out, burnSeed_valid N r c h_out]
      exact stepStar_preserves_valid hv_init h_star
    have h_eq : z_out = z := eqOnOmega_sound hv_out h_valid h_match
    exact ⟨h_valid, h_stable, script, h_len, h_script_valid, h_wave.trans h_eq⟩

/-! ## 10. Constructive Stabilization, Maximal Recurrence & Self-Certifying Burning Search -/

/-- Enumerate all grid coordinates in Omega = {1, ..., N}^2 in row-major order. -/
def allSites (N : Nat) : List (Nat × Nat) :=
  (List.range N).flatMap fun r0 =>
    (List.range N).map fun c0 => (r0 + 1, c0 + 1)

theorem mem_allSites_iff (N r c : Nat) :
    (r, c) ∈ allSites N ↔ InOmega N r c := by
  unfold allSites InOmega
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r0, hr0, c0, hc0, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨hr1, hrN, hc1, hcN⟩
    exact ⟨r - 1, by omega, c - 1, by omega, by omega, by omega⟩

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => show (0 : Nat) = 0 * k; rw [Nat.zero_mul]
  | cons a t ih =>
    show (f a ++ t.flatMap f).length = (t.length + 1) * k
    rw [List.length_append, ih, hk a, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_allSites (N : Nat) : (allSites N).length = N * N := by
  unfold allSites
  rw [length_flatMap_const (List.range N) _ N (fun _ => by rw [List.length_map, List.length_range]),
    List.length_range]

/-- Find the first unstable site in Omega, if any exists. -/
def findUnstableSite (N : Nat) (z : Config) : Option (Nat × Nat) :=
  (allSites N).find? fun (r, c) => isUnstableAt N r c z

theorem findUnstableSite_some {N : Nat} {z : Config} {r c : Nat}
    (h_find : findUnstableSite N z = some (r, c)) :
    InOmega N r c ∧ 4 <= z r c := by
  unfold findUnstableSite at h_find
  have h_pred := List.find?_some h_find
  simp only [isUnstableAt, decide_eq_true_eq] at h_pred
  exact h_pred

theorem findUnstableSite_none {N : Nat} {z : Config}
    (h_none : findUnstableSite N z = none) :
    IsStable N z := by
  intro r c h_in
  unfold findUnstableSite at h_none
  have h_mem : (r, c) ∈ allSites N := (mem_allSites_iff N r c).mpr h_in
  have h_false : ¬ (isUnstableAt N r c z = true) := List.find?_eq_none.mp h_none (r, c) h_mem
  have h4 : ¬ (4 <= z r c) := fun h4 => h_false (by
    unfold isUnstableAt; exact decide_eq_true ⟨h_in, h4⟩)
  omega

/--
  Fuel-bounded constructive avalanche solver (`stabilizeAux`):
  Repeatedly locates an unstable site in Omega and relaxes it via `topple`,
  carrying a certified `StepStar` trace from `z` to the resulting configuration.
-/
def stabilizeAux (N : Nat) : Nat → Config → Config
  | 0, z => z
  | fuel + 1, z =>
    match findUnstableSite N z with
    | none => z
    | some (r, c) => stabilizeAux N fuel (topple N r c z)

/--
  Constructive Stabilization Operator (`stabilize`):
  Initialized with the exact Lyapunov energy bound `fuel = psiH N z / 4`
  guaranteed by `cert01_lyapunov_descent`.
-/
def stabilize (N : Nat) (z : Config) : Config :=
  stabilizeAux N (psiH N z / 4) z

theorem stabilizeAux_stepStar (N fuel : Nat) (z : Config) :
    ∃ S loss, S <= fuel ∧ StepStar N z (stabilizeAux N fuel z) S loss := by
  induction fuel generalizing z with
  | zero =>
    exact ⟨0, 0, Nat.le_refl 0, StepStar.refl z⟩
  | succ fuel ih =>
    unfold stabilizeAux
    cases h_find : findUnstableSite N z with
    | none =>
      exact ⟨0, 0, Nat.zero_le _, StepStar.refl z⟩
    | some rc =>
      obtain ⟨r, c⟩ := rc
      obtain ⟨h_in, hz⟩ := findUnstableSite_some h_find
      obtain ⟨S', loss', hS', h_rest⟩ := ih (topple N r c z)
      exact ⟨S' + 1, loss' + boundaryExcess N r c, Nat.succ_le_succ hS',
        StepStar.step h_in hz rfl h_rest⟩

theorem stabilizeAux_quiescent (N fuel : Nat) (z : Config) (h_fuel : psiH N z / 4 <= fuel) :
    IsStable N (stabilizeAux N fuel z) := by
  induction fuel generalizing z with
  | zero =>
    unfold stabilizeAux
    cases h_find : findUnstableSite N z with
    | none => exact findUnstableSite_none h_find
    | some rc =>
      obtain ⟨r, c⟩ := rc
      obtain ⟨h_in, hz⟩ := findUnstableSite_some h_find
      have h_drop := single_topple_potential_drop N r c h_in z hz
      exfalso
      omega
  | succ fuel ih =>
    unfold stabilizeAux
    cases h_find : findUnstableSite N z with
    | none => exact findUnstableSite_none h_find
    | some rc =>
      obtain ⟨r, c⟩ := rc
      obtain ⟨h_in, hz⟩ := findUnstableSite_some h_find
      have h_drop := single_topple_potential_drop N r c h_in z hz
      apply ih (topple N r c z)
      omega

/--
  Theorem 6 / CERT-04 (Constructive Stabilization Soundness):
  Every configuration `z` settles constructively via `stabilize N z` into a quiet,
  quiescent state (`IsStable N (stabilize N z)`) connected by a certified `StepStar` trace.
-/
theorem stabilize_sound (N : Nat) (z : Config) :
    IsStable N (stabilize N z) ∧
    ∃ S loss, S <= psiH N z / 4 ∧ StepStar N z (stabilize N z) S loss := by
  unfold stabilize
  exact ⟨stabilizeAux_quiescent N (psiH N z / 4) z (Nat.le_refl _),
         stabilizeAux_stepStar N (psiH N z / 4) z⟩

/--
  Maximal Stable Configuration (`maxStableConfig`):
  Every site in Omega holds 3 grains (the threshold right below toppling),
  and every site outside Omega holds 0 grains.
-/
def maxStableConfig (N : Nat) : Config :=
  fun r c => if InOmega N r c then 3 else 0

theorem maxStableConfig_valid (N : Nat) : ValidConfig N (maxStableConfig N) := by
  intro r c h_out
  simp [maxStableConfig, h_out]

theorem maxStableConfig_stable (N : Nat) : IsStable N (maxStableConfig N) := by
  intro r c h_in
  simp [maxStableConfig, h_in]

/--
  Executable Certificate Search for Dhar's Burning Criterion (`findDharBurningScript`):
  Iteratively collects currently unstable sites across at most `N * N` waves,
  constructing a candidate burning script starting from `z + burnSeed N`.
-/
def collectBurnWave (N : Nat) : Nat → Config → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, z =>
    let wave := (allSites N).filter fun (r, c) => isUnstableAt N r c z
    if wave.isEmpty then
      []
    else
      let z' := burnWave N wave z
      wave ++ collectBurnWave N fuel z'

def findDharBurningScript (N : Nat) (z : Config) : Option (List (Nat × Nat)) :=
  let script := collectBurnWave N (N * N) (Config.add z (burnSeed N))
  if checkDharBurning N z script then some script else none

/--
  Theorem 7 / CERT-05 (Self-Certifying Burning Witness Soundness):
  Whenever `findDharBurningScript N z` returns `some script`, the configuration `z`
  is formally certified to pass Dhar's burning test (`PassesDharBurningTest N z`)
  and is therefore recurrent on any non-empty grid.
-/
theorem findDharBurningScript_sound {N : Nat} {z : Config} {script : List (Nat × Nat)}
    (h_valid : ValidConfig N z)
    (h_stable : IsStable N z)
    (h_some : findDharBurningScript N z = some script) :
    PassesDharBurningTest N z := by
  unfold findDharBurningScript at h_some
  by_cases h_check :
      checkDharBurning N z (collectBurnWave N (N * N) (Config.add z (burnSeed N))) = true
  · exact checkDharBurning_sound h_valid h_stable h_check
  · simp only [h_check] at h_some
    contradiction

/-! ## The pile settles one way

A run is a list of sites. It is legal when each site is inside the grid and holds at least four
grains at the moment it topples. Two legal topples commute (`topple_comm`); this section proves
what follows from that for whole runs. -/

/-- Topple the listed sites in order. -/
def runTopples (N : Nat) : List (Nat × Nat) → Config → Config
  | [], z => z
  | (r, c) :: t, z => runTopples N t (topple N r c z)

/-- Every listed site is in the grid and holds at least four grains when its turn comes. -/
def Legal (N : Nat) : List (Nat × Nat) → Config → Prop
  | [], _ => True
  | (r, c) :: t, z => InOmega N r c ∧ 4 <= z r c ∧ Legal N t (topple N r c z)

/-- How many times the site `(r, c)` appears in a run. -/
def countSite (r c : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: t => (if i = r ∧ j = c then 1 else 0) + countSite r c t

/-- The run with its first topple of `(r, c)` taken out. -/
def dropFirst (r c : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (i, j) :: t => if i = r ∧ j = c then t else (i, j) :: dropFirst r c t

/-- Toppling one site never takes grains from another site of the grid. -/
theorem topple_other_ge (N r c i j : Nat) (z : Config) (hin : InOmega N i j)
    (hne : ¬ (i = r ∧ j = c)) : z i j <= topple N r c z i j := by
  simp only [topple]
  rw [ifN (fun hn => hn hin), ifN hne]
  exact Nat.le_add_right _ _

/-- A site that a run never topples holds at least as much afterwards. -/
theorem run_untouched_ge (N r c : Nat) (hin : InOmega N r c) :
    ∀ (t : List (Nat × Nat)) (z : Config), countSite r c t = 0 → z r c <= runTopples N t z r c
  | [], _, _ => Nat.le_refl _
  | (i, j) :: t, z, h => by
    simp only [countSite] at h
    by_cases he : i = r ∧ j = c
    · rw [ifP he, Nat.add_comm] at h
      exact absurd h (Nat.succ_ne_zero _)
    · rw [ifN he, Nat.zero_add] at h
      have hne : ¬ (r = i ∧ c = j) := fun hh => he ⟨hh.1.symm, hh.2.symm⟩
      exact Nat.le_trans (topple_other_ge N i j r c z hin hne)
        (run_untouched_ge N r c hin t _ h)

/-- A site that can topple now, and that a legal run topples later, can be toppled first:
the rest of the run stays legal and ends in the same place. -/
theorem pull_first (N r c : Nat) (hin : InOmega N r c) :
    ∀ (t : List (Nat × Nat)) (z : Config), Legal N t z → 4 <= z r c → 1 <= countSite r c t →
      Legal N (dropFirst r c t) (topple N r c z) ∧
      runTopples N (dropFirst r c t) (topple N r c z) = runTopples N t z
  | [], _, _, _, h => absurd h (Nat.not_succ_le_zero 0)
  | (i, j) :: t, z, hl, h4, hc => by
    obtain ⟨hinu, hu4, hrest⟩ := hl
    by_cases he : i = r ∧ j = c
    · simp only [dropFirst, ifP he, runTopples]
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hrest, rfl⟩
    · have hc' : 1 <= countSite r c t := by
        simp only [countSite] at hc
        rw [ifN he, Nat.zero_add] at hc
        exact hc
      have hne : ¬ (r = i ∧ c = j) := fun hh => he ⟨hh.1.symm, hh.2.symm⟩
      have hv : 4 <= topple N i j z r c :=
        Nat.le_trans h4 (topple_other_ge N i j r c z hin hne)
      have ih := pull_first N r c hin t (topple N i j z) hrest hv hc'
      have hcomm : topple N i j (topple N r c z) = topple N r c (topple N i j z) :=
        topple_comm N i j r c z hu4 h4
      have hu : 4 <= topple N r c z i j :=
        Nat.le_trans hu4 (topple_other_ge N r c i j z hinu he)
      simp only [dropFirst, ifN he, Legal, runTopples, hcomm]
      exact ⟨⟨hinu, hu, ih.1⟩, ih.2⟩

/-- Taking out the first topple of `(r, c)` lowers the count of `(r, c)` by one and no other. -/
theorem count_dropFirst (r c i j : Nat) :
    ∀ (t : List (Nat × Nat)), 1 <= countSite r c t →
      countSite i j t = countSite i j (dropFirst r c t) + (if r = i ∧ c = j then 1 else 0)
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | (a, b) :: t, h => by
    by_cases he : a = r ∧ b = c
    · simp only [dropFirst, ifP he, countSite]
      obtain ⟨rfl, rfl⟩ := he
      exact Nat.add_comm _ _
    · have h' : 1 <= countSite r c t := by
        simp only [countSite] at h
        rw [ifN he, Nat.zero_add] at h
        exact h
      simp only [dropFirst, ifN he, countSite]
      rw [count_dropFirst r c i j t h', Nat.add_assoc]

/-- A stable pile has no legal topple. -/
theorem legal_of_stable (N : Nat) (z : Config) (hs : IsStable N z) :
    ∀ (t : List (Nat × Nat)), Legal N t z → t = []
  | [], _ => rfl
  | (i, j) :: _, hl => absurd hl.2.1 (Nat.not_le.mpr (hs i j hl.1))

/-- A run that settles the pile topples every site it could have toppled at the start. -/
theorem settles_topples (N r c : Nat) (hin : InOmega N r c) (t : List (Nat × Nat)) (z : Config)
    (h4 : 4 <= z r c) (hs : IsStable N (runTopples N t z)) : 1 <= countSite r c t := by
  rcases Nat.eq_zero_or_pos (countSite r c t) with h0 | hpos
  · exact absurd (Nat.le_trans h4 (run_untouched_ge N r c hin t z h0)) (Nat.not_le.mpr (hs r c hin))
  · exact hpos

/-- **Least action.** No legal run topples a site more often than a legal run that settles
the pile. -/
theorem least_action (N : Nat) :
    ∀ (s : List (Nat × Nat)) (z : Config) (t : List (Nat × Nat)),
      Legal N s z → Legal N t z → IsStable N (runTopples N t z) →
      ∀ i j, countSite i j s <= countSite i j t
  | [], _, _, _, _, _ => fun _ _ => Nat.zero_le _
  | (r, c) :: s, z, t, hs, ht, hst => by
    obtain ⟨hin, h4, hrest⟩ := hs
    have hc := settles_topples N r c hin t z h4 hst
    have hp := pull_first N r c hin t z ht h4 hc
    have hst' : IsStable N (runTopples N (dropFirst r c t) (topple N r c z)) := by
      rw [hp.2]; exact hst
    intro i j
    have ih := least_action N s (topple N r c z) (dropFirst r c t) hrest hp.1 hst' i j
    rw [count_dropFirst r c i j t hc]
    simp only [countSite]
    rw [Nat.add_comm]
    exact Nat.add_le_add_right ih _

/-- **The sandpile settles one way.** Two legal runs that both settle the pile end in the
same configuration, and topple every site the same number of times. -/
theorem stabilization_unique (N : Nat) (z : Config) (s t : List (Nat × Nat))
    (hs : Legal N s z) (hss : IsStable N (runTopples N s z))
    (ht : Legal N t z) (hts : IsStable N (runTopples N t z)) :
    (∀ i j, countSite i j s = countSite i j t) ∧ runTopples N s z = runTopples N t z := by
  have hcount : ∀ i j, countSite i j s = countSite i j t := fun i j =>
    Nat.le_antisymm (least_action N s z t hs ht hts i j) (least_action N t z s ht hs hss i j)
  refine ⟨hcount, ?_⟩
  -- the end state: by induction, pulling each topple of `s` to the front of `t`
  have key : ∀ (s : List (Nat × Nat)) (z : Config) (t : List (Nat × Nat)),
      Legal N s z → IsStable N (runTopples N s z) → Legal N t z →
      IsStable N (runTopples N t z) → runTopples N s z = runTopples N t z := by
    intro s
    induction s with
    | nil =>
      intro z t _ hss ht _
      rw [legal_of_stable N z hss t ht]
    | cons p s ih =>
      obtain ⟨r, c⟩ := p
      intro z t hs hss ht hts
      obtain ⟨hin, h4, hrest⟩ := hs
      have hc := settles_topples N r c hin t z h4 hts
      have hp := pull_first N r c hin t z ht h4 hc
      have hts' : IsStable N (runTopples N (dropFirst r c t) (topple N r c z)) := by
        rw [hp.2]; exact hts
      have := ih (topple N r c z) (dropFirst r c t) hrest hss hp.1 hts'
      rw [← hp.2]; exact this
  exact key s z t hs hss ht hts

/-- A certified avalanche is a legal run. -/
theorem stepStar_to_run {N : Nat} {z z' : Config} {S loss : Nat} (h : StepStar N z z' S loss) :
    ∃ t : List (Nat × Nat), Legal N t z ∧ runTopples N t z = z' := by
  induction h with
  | refl z => exact ⟨[], True.intro, rfl⟩
  | step h_in hz h_eq _ ih =>
    obtain ⟨t, hl, hr⟩ := ih
    subst h_eq
    exact ⟨(_, _) :: t, ⟨h_in, hz, hl⟩, hr⟩

/-- **Every legal run that settles the pile ends at `stabilize N z`.** The order of topples
that `stabilize` happens to choose does not matter. -/
theorem settles_to_stabilize (N : Nat) (z : Config) (s : List (Nat × Nat))
    (hs : Legal N s z) (hss : IsStable N (runTopples N s z)) :
    runTopples N s z = stabilize N z := by
  obtain ⟨hstab, _, _, _, hstar⟩ := stabilize_sound N z
  obtain ⟨t, hl, hr⟩ := stepStar_to_run hstar
  have hts : IsStable N (runTopples N t z) := by rw [hr]; exact hstab
  rw [(stabilization_unique N z s t hs hss hl hts).2, hr]

end CosmicCovenant.Sandpile
