import CosmicCovenant.Abstract.Mean
import CosmicCovenant.Protocol.FFI
import CosmicCovenant.Protocol.Outcomes
import CosmicCovenant.Protocol.Codec

/-!
# Former names

Names of earlier releases, kept so that code which uses them still compiles, with a warning that says
what to use now. Three aliases about strict equilibria are stated for payoffs in `ℕ` and with the
usual definition (`IsStrictNash`); the others have their former statements. Not every former name is
kept.
-/

universe u

namespace CosmicCovenant.Abstract

@[deprecated "use `sweep_settled_from`" (since := "2026-12-28")]
theorem sweep_stabilises {ι : Type u} [DecidableEq ι] {L : List ι} (hL : L.Nodup) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (n : Nat) (f : ι → Nat)
    (hf : sqSumOver L f ≤ n) :
    ∃ k, k ≤ n ∧ sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f :=
  ⟨n, Nat.le_refl _, sweep_settled_from hL c pairs hS f
    (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (excessPotential_le _ _) hf))⟩

@[deprecated "use `sweep_settled_from`" (since := "2026-12-28")]
theorem sweep_stabilises_half {ι : Type u} [DecidableEq ι] {L : List ι} (hL : L.Nodup) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (f : ι → Nat) :
    ∃ k, k ≤ sqSumOver L f / 2 ∧
      sweep c pairs (iter (sweep c pairs) k f) = iter (sweep c pairs) k f :=
  ⟨_, Nat.le_refl _, sweep_settled_from hL c pairs hS f (half_excessPotential_le _ _)⟩

@[deprecated "use `run_stays_of_settled`" (since := "2026-12-28")]
theorem run_stays_of_balanced {ι : Type u} [DecidableEq ι] (c : Nat) (s : Nat → ι × ι)
    (f : ι → Nat) (_hf : ∀ i, c ≤ f i) (pairs : List (ι × ι)) (hsp : ∀ t, s t ∈ pairs) (T : Nat)
    (hbal : ∀ e ∈ pairs, run c s f T e.1 ≤ run c s f T e.2 + 1) :
    ∀ i, run c s f (T + i) = run c s f T :=
  fun i => run_stays_of_settled c s f T (fun t _ => Or.inr (hbal _ (hsp t))) _ (Nat.le_add_right T i)

@[deprecated "use `run_floor`" (since := "2026-12-28")]
theorem run_lower_bound {ι : Type u} [DecidableEq ι] (c : Nat) (s : Nat → ι × ι) (f : ι → Nat)
    (hf : ∀ i, c ≤ f i) : ∀ t, ∀ i, c ≤ run c s f t i :=
  fun t i => Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl c, hf i⟩) (run_floor c s f i t)

@[deprecated "use `sqSumOver_minimal_iff`" (since := "2026-12-28")]
theorem sqSumOver_le_of_profile {ι : Type u} (q : Nat) (f g : ι → Nat) (L : List ι)
    (hvals : ∀ i ∈ L, f i = q ∨ f i = q + 1) (hsum : sumOver L g = sumOver L f) :
    sqSumOver L f ≤ sqSumOver L g := by
  have h1 := bracket_sumOver_eq q f L hvals
  have h2 := bracket_sumOver_le q g L
  rw [hsum] at h2
  omega

@[deprecated "use `sweep_within_one_of_mean`" (since := "2026-12-28")]
theorem sweep_reaches_mean {ι : Type u} [DecidableEq ι] {L : List ι} (hL : L.Nodup)
    (_hne : L ≠ []) (c : Nat) (pairs : List (ι × ι)) (hS : Supported L pairs)
    (hC : Complete L pairs) (f : ι → Nat) (hf : ∀ i, c ≤ f i) :
    ∃ k, k ≤ excessPotential L f / 2 ∧ ∀ i ∈ L,
      L.length * iter (sweep c pairs) k f i < sumOver L f + L.length ∧
      sumOver L f < L.length * iter (sweep c pairs) k f i + L.length :=
  ⟨_, Nat.le_refl _, sweep_within_one_of_mean hL c pairs hS hC f
    (length_mul_le_sumOver (fun i _ => hf i)) (Nat.le_refl _)⟩

@[deprecated "use `excessPotential_add_sqSumOver`" (since := "2026-12-28")]
theorem excessPotential_drop {ι : Type u} {L : List ι} {f g : ι → Nat}
    (hsum : sumOver L g = sumOver L f) (h : sqSumOver L g + 2 ≤ sqSumOver L f) :
    excessPotential L g + 2 ≤ excessPotential L f := by
  have := excessPotential_add_sqSumOver hsum
  omega

@[deprecated "use `sumOver_perturbedShift_le`, `sumOver_le_perturbedShift_add`"
  (since := "2026-11-30")]
theorem sumOver_perturbedShift_bounds {ι : Type u} [DecidableEq ι] {L : List ι} (hL : L.Nodup)
    (c e b : Nat) (f : ι → Nat) (hf : ∀ i, c ≤ f i) {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (perturbedShift c e b f u v) ≤ sumOver L f ∧
      sumOver L f ≤ sumOver L (perturbedShift c e b f u v) + (e - b) :=
  ⟨sumOver_perturbedShift_le c e b f hL hu hv (hf v),
    sumOver_le_perturbedShift_add c e b f hL hu hv⟩

end CosmicCovenant.Abstract

namespace CosmicCovenant

open CosmicCovenant.Algebra

@[deprecated "use `OrderedTruncMonoid.lt_iff_le_not_le`" (since := "2026-12-28")]
theorem OrderedTruncMonoid.lt_irrefl {α : Type u} [OrderedTruncMonoid α] (a : α) : ¬a < a :=
  fun h => ((OrderedTruncMonoid.lt_iff_le_not_le a a).1 h).2 (OrderedCommMonoid.le_refl a)

@[deprecated "use `iterated_any_moves_le`" (since := "2026-12-28")]
theorem iterated_care_dominates_unilateral_deviation {α : Type u} [OrderedTruncMonoid α]
    {B S P : α} (hPenalty : S ≤ P) (hist : List (Strategy × Strategy)) :
    iteratedPayoff (hist.map (fun p => (.Defect, p.2))) B S P ≤
      iteratedPayoff (hist.map (fun p => (.Care, p.2))) B S P := by
  have h := iterated_any_moves_le (B := B) hPenalty (hist.map (fun p => (Strategy.Defect, p.2)))
  rw [List.map_map] at h
  exact h

@[deprecated "use `isNash_iff`" (since := "2026-12-28")]
theorem defect_defect_nash {α : Type u} [OrderedTruncMonoid α] (B S P : α) :
    payoff .Care .Defect B S P ≤ payoff .Defect .Defect B S P :=
  OrderedCommMonoid.le_refl 0

@[deprecated "use `strict_nash_profile_iff`" (since := "2026-12-28")]
theorem care_strict_nash {B S P : Nat} (hB : 0 < B) (hSP : S < P) :
    IsStrictNash B S P .Care .Care :=
  (strict_nash_profile_iff B S P _ _).2 ⟨⟨rfl, rfl⟩, hB, hSP⟩

@[deprecated "use `strict_nash_profile_iff`" (since := "2026-12-28")]
theorem defect_not_strict_nash (B S P : Nat) : ¬IsStrictNash B S P .Defect .Defect :=
  fun h => Strategy.noConfusion ((strict_nash_profile_iff B S P _ _).1 h).1.1

@[deprecated "use `strict_nash_profile_iff`" (since := "2026-12-28")]
theorem strict_nash_iff_care {B S P : Nat} (hB : 0 < B) (hSP : S < P) (s : Strategy) :
    IsStrictNash B S P s s ↔ s = .Care :=
  ⟨fun h => ((strict_nash_profile_iff B S P s s).1 h).1.1,
    fun h => (strict_nash_profile_iff B S P s s).2 ⟨⟨h, h⟩, hB, hSP⟩⟩

@[deprecated "use `Network.mutualAidShockStep_eq_of_resilience`" (since := "2026-12-28")]
theorem sanctuary_shock_healing {α : Type u} [OrderedTruncMonoid α]
    {harm shock xi_max eta gamma : α}
    (hHarm : harm ≤ eta) (hShock : shock ≤ xi_max) (hResilience : xi_max + eta ≤ gamma) :
    (harm + shock) - gamma = 0 := by
  apply OrderedTruncMonoid.sub_eq_zero_of_le
  have h1 : harm + shock ≤ eta + xi_max := add_le_add hHarm hShock
  rw [OrderedCommMonoid.add_comm eta xi_max] at h1
  exact OrderedCommMonoid.le_trans h1 hResilience

@[deprecated "use `Abstract.sumOver_shift`" (since := "2026-12-28")]
theorem conservation_of_flourishing {a b : Nat} (_hLe : b ≤ a) :
    let δ := optimalDelta a b
    (a - δ) + (b + δ) = a + b := by
  dsimp [optimalDelta]
  omega

@[deprecated "use `Abstract.sq_shift_identity`" (since := "2026-12-28")]
theorem pairEnergy_drop_exact (a b d : Nat) (hBound : 2 * d ≤ a - b) :
    pairEnergy (a - d) (b + d) + 2 * d * ((a - b) - 2 * d) + 2 * d * d = pairEnergy a b :=
  Abstract.sq_shift_identity a b d hBound

@[deprecated "use `pairEnergy_lt_iff`" (since := "2026-12-28")]
theorem lyapunov_arbitrary_transfer_descent {a b d : Nat} (hd_pos : 0 < d)
    (hd_bound : 2 * d ≤ a - b) :
    pairEnergy (a - d) (b + d) < pairEnergy a b :=
  (pairEnergy_lt_iff a b d (by omega)).2 ⟨hd_pos, by omega⟩

@[deprecated "use `pairEnergy_lt_iff`" (since := "2026-12-28")]
theorem lyapunov_strict_descent {a b : Nat} (hGap : b + 2 ≤ a) :
    let δ := optimalDelta a b
    pairEnergy (a - δ) (b + δ) < pairEnergy a b := by
  dsimp only [optimalDelta]
  exact (pairEnergy_lt_iff a b _ (by omega)).2 ⟨by omega, by omega⟩

@[deprecated "use `Abstract.guardedShift_floor`" (since := "2026-12-28")]
theorem dignity_floor_preserved {a b f_min : Nat} (ha : f_min ≤ a) (hb : f_min ≤ b) :
    let δ := optimalDelta a b
    f_min ≤ a - δ ∧ f_min ≤ b + δ := by
  dsimp [optimalDelta]
  exact ⟨by omega, by omega⟩

end CosmicCovenant

namespace CosmicCovenant.Network

open CosmicCovenant.Algebra CosmicCovenant.Abstract

private theorem le_of_min_le {c x y : Nat} (h : min c x ≤ y) (hx : c ≤ x) : c ≤ y :=
  Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl c, hx⟩) h

@[deprecated "use `sumOver_deltaVec`" (since := "2026-11-30")]
theorem foldSum_deltaVec_of_mem {ι : Type u} [DecidableEq ι] (xs : List ι) (hNodup : xs.Nodup)
    (idx : ι) (hMem : idx ∈ xs) (val : Nat) :
    foldSum (xs.map (deltaVec idx val)) = val :=
  sumOver_indicator hNodup hMem val

@[deprecated "use `transfer_totalMass`" (since := "2026-11-30")]
theorem network_mass_conservation {ι : Type u} [DecidableEq ι] (P : Population ι)
    (F : ι → Nat) {u v : ι} (hu : u ∈ P.agents) (hv : v ∈ P.agents)
    (hNe : u ≠ v) (δ : Nat) (hLe : δ ≤ F u) :
    totalMass P (transfer F u v δ) = totalMass P F :=
  transfer_totalMass P F hu hv hNe hLe

@[deprecated "use `transfer_floor`" (since := "2026-11-30")]
theorem network_dignity_invariant {ι : Type u} [DecidableEq ι]
    (F : ι → Nat) (f_min : Nat) (hFloor : ∀ i, f_min ≤ F i)
    (u v : ι) (δ : Nat) (hSafe : δ ≤ F u - f_min) :
    ∀ k, f_min ≤ transfer F u v δ k :=
  fun k => le_of_min_le (transfer_floor F f_min u v hSafe k) (hFloor k)

@[deprecated "use `transfer_systemEnergy_lt`" (since := "2026-11-30")]
theorem network_arbitrary_descent {ι : Type u} [DecidableEq ι] (P : Population ι)
    (F : ι → Nat) {u v : ι} (hu : u ∈ P.agents) (hv : v ∈ P.agents)
    (_hNe : u ≠ v) (δ : Nat) (hPos : 0 < δ) (hBound : 2 * δ ≤ F u - F v) :
    systemEnergy P (transfer F u v δ) < systemEnergy P F :=
  transfer_systemEnergy_lt P F hu hv hPos (by omega)

@[deprecated "use `mutualAidStep_totalMass`, `mutualAidStep_floor`, `mutualAidStep_systemEnergy_le`"
  (since := "2026-11-30")]
theorem mutualAidStep_invariants {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    {u v : ι} (hu : u ∈ P.agents) (hv : v ∈ P.agents) :
    totalMass P (mutualAidStep f_min F u v) = totalMass P F ∧
      (∀ i, f_min ≤ mutualAidStep f_min F u v i) ∧
      systemEnergy P (mutualAidStep f_min F u v) ≤ systemEnergy P F :=
  ⟨mutualAidStep_totalMass P f_min F hu hv, fun i => le_of_min_le (mutualAidStep_floor f_min F u v i) (hFloor i),
    mutualAidStep_systemEnergy_le P f_min F hu hv⟩

@[deprecated "use `mutualAidShockStep_floor`, `mutualAidShockStep_eq_of_healed`"
  (since := "2026-11-30")]
theorem mutualAidShockStep_dignity_and_sanctuary {ι : Type u} [DecidableEq ι]
    (f_min shock gamma : Nat) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) (u v : ι) :
    (∀ i, f_min ≤ mutualAidShockStep f_min shock gamma F u v i) ∧
      (shock ≤ gamma →
        mutualAidShockStep f_min shock gamma F u v = mutualAidStep f_min F u v) :=
  ⟨fun i => le_of_min_le (mutualAidShockStep_floor f_min shock gamma F u v i) (hFloor i),
    mutualAidShockStep_eq_of_healed f_min shock gamma F u v (hFloor v)⟩

@[deprecated "use `scheduleStep_totalMass`, `scheduleStep_floor`, `scheduleStep_systemEnergy_le`"
  (since := "2026-11-30")]
theorem scheduleStep_invariants {ι : Type u} [DecidableEq ι] (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) :
    totalMass P (scheduleStep f_min sched F) = totalMass P F ∧
      (∀ i, f_min ≤ scheduleStep f_min sched F i) ∧
      systemEnergy P (scheduleStep f_min sched F) ≤ systemEnergy P F :=
  ⟨scheduleStep_totalMass P f_min sched hValid F,
    fun i => le_of_min_le (scheduleStep_floor f_min sched F i) (hFloor i),
    scheduleStep_systemEnergy_le P f_min sched hValid F⟩

@[deprecated "use `iteratedScheduleStep_totalMass`, `iteratedScheduleStep_floor`, `iteratedScheduleStep_systemEnergy_le`"
  (since := "2026-11-30")]
theorem iteratedScheduleStep_invariants {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (epochs : Nat) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    totalMass P (iteratedScheduleStep f_min sched epochs F) = totalMass P F ∧
      (∀ i, f_min ≤ iteratedScheduleStep f_min sched epochs F i) ∧
      systemEnergy P (iteratedScheduleStep f_min sched epochs F) ≤ systemEnergy P F :=
  ⟨iteratedScheduleStep_totalMass P f_min sched hValid epochs F,
    fun i => le_of_min_le (iteratedScheduleStep_floor f_min sched epochs F i) (hFloor i),
    iteratedScheduleStep_systemEnergy_le P f_min sched hValid epochs F⟩

@[deprecated "use `scheduleStep_systemEnergy_lt_or_fixed`" (since := "2026-11-30")]
theorem scheduleStep_strict_descent_or_fixed_point {ι : Type u} [DecidableEq ι]
    (P : Population ι) (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (F : ι → Nat) :
    systemEnergy P (scheduleStep f_min sched F) < systemEnergy P F ∨
      IsScheduleFixedPoint f_min sched F :=
  scheduleStep_systemEnergy_lt_or_fixed P f_min sched hValid F

@[deprecated "use `iteratedScheduleStep_succ`" (since := "2026-11-30")]
theorem iteratedScheduleStep_succ_right {ι : Type u} [DecidableEq ι]
    (f_min : Nat) (sched : List (ι × ι)) (epochs : Nat) (F : ι → Nat) :
    iteratedScheduleStep f_min sched (epochs + 1) F =
      scheduleStep f_min sched (iteratedScheduleStep f_min sched epochs F) :=
  iteratedScheduleStep_succ f_min sched epochs F

@[deprecated "use `iteratedScheduleStep_of_fixed`" (since := "2026-11-30")]
theorem iteratedScheduleStep_fixed_point_stable {ι : Type u} [DecidableEq ι]
    (f_min : Nat) (sched : List (ι × ι)) (F : ι → Nat)
    (hFix : IsScheduleFixedPoint f_min sched F) (k : Nat) :
    iteratedScheduleStep f_min sched k F = F :=
  iteratedScheduleStep_of_fixed f_min sched F hFix k

@[deprecated "use `scheduleStep_fixed_iff_balanced`" (since := "2026-11-30")]
theorem scheduleStep_fixed_point_iff_balanced {ι : Type u} [DecidableEq ι]
    (P : Population ι) (f_min : Nat) (sched : List (ι × ι)) (_hValid : ValidSchedule P sched)
    (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    IsScheduleFixedPoint f_min sched F ↔ ∀ e ∈ sched, F e.1 ≤ F e.2 + 1 :=
  scheduleStep_fixed_iff_balanced f_min sched F (fun e _ => hFloor e.2)

@[deprecated "use `shockStreamStep_floor`" (since := "2026-11-30")]
theorem shockStreamStep_dignity_invariant {ι : Type u} [DecidableEq ι] (f_min : Nat)
    (events : List (ShockEvent ι)) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    ∀ i, f_min ≤ shockStreamStep f_min events F i :=
  fun i => le_of_min_le (shockStreamStep_floor f_min events F i) (hFloor i)

@[deprecated "use `shockStreamStep_eq_scheduleStep_of_healed`" (since := "2026-11-30")]
theorem shockStreamStep_sanctuary_equivalence {ι : Type u} [DecidableEq ι] (f_min : Nat)
    (events : List (ShockEvent ι)) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    (hAllHeal : ∀ ev ∈ events, ev.shock ≤ ev.gamma) :
    shockStreamStep f_min events F =
      scheduleStep f_min (events.map (fun ev => (ev.donor, ev.recipient))) F :=
  shockStreamStep_eq_scheduleStep_of_healed f_min events F (fun ev _ => hFloor ev.recipient) hAllHeal

@[deprecated "use `shockStreamStep_totalMass_le`, `totalMass_le_shockStreamStep_add`"
  (since := "2026-11-30")]
theorem shockStreamStep_mass_bounds {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) (events : List (ShockEvent ι)) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    (hRoutes : ∀ ev ∈ events, ev.donor ∈ P.agents ∧ ev.recipient ∈ P.agents) :
    totalMass P (shockStreamStep f_min events F) ≤ totalMass P F ∧
      totalMass P F ≤ totalMass P (shockStreamStep f_min events F) + totalNetShock events :=
  ⟨shockStreamStep_totalMass_le P f_min events F (fun i _ => hFloor i) hRoutes,
    totalMass_le_shockStreamStep_add P f_min events F hRoutes⟩

@[deprecated "use `iteratedScheduleStep_settled`" (since := "2026-12-28")]
theorem iteratedScheduleStep_converges {ι : Type u} [DecidableEq ι] (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (bound : Nat)
    (F : ι → Nat) (hBound : systemEnergy P F ≤ bound) :
    ∃ k ≤ bound, IsScheduleFixedPoint f_min sched (iteratedScheduleStep f_min sched k F) :=
  ⟨bound, Nat.le_refl _, iteratedScheduleStep_settled P f_min sched hValid F
    (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (excessPotential_le _ _) hBound))⟩

@[deprecated "use `iteratedScheduleStep_settled`" (since := "2026-12-28")]
theorem iteratedScheduleStep_converges_half {ι : Type u} [DecidableEq ι] (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (F : ι → Nat) :
    ∃ k ≤ systemEnergy P F / 2,
      IsScheduleFixedPoint f_min sched (iteratedScheduleStep f_min sched k F) :=
  ⟨_, Nat.le_refl _, iteratedScheduleStep_settled P f_min sched hValid F
    (half_excessPotential_le _ _)⟩

@[deprecated "use `iteratedScheduleStep_settled`" (since := "2026-12-28")]
theorem iteratedScheduleStep_converges_excess {ι : Type u} [DecidableEq ι] (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (F : ι → Nat) :
    ∃ k ≤ excessPotential P.agents F / 2,
      IsScheduleFixedPoint f_min sched (iteratedScheduleStep f_min sched k F) :=
  ⟨_, Nat.le_refl _, iteratedScheduleStep_settled P f_min sched hValid F (Nat.le_refl _)⟩

@[deprecated "use `iteratedScheduleStep_within_one_of_mean`" (since := "2026-12-28")]
theorem iteratedScheduleStep_reaches_mean {ι : Type u} [DecidableEq ι] (P : Population ι)
    (hne : P.agents ≠ []) (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (hC : Complete P.agents sched) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    ∃ k ≤ excessPotential P.agents F / 2, ∀ i ∈ P.agents,
      P.agents.length * iteratedScheduleStep f_min sched k F i <
          totalMass P F + P.agents.length ∧
        totalMass P F < P.agents.length * iteratedScheduleStep f_min sched k F i +
          P.agents.length :=
  have _ := hne
  ⟨_, Nat.le_refl _, iteratedScheduleStep_within_one_of_mean P f_min sched hValid hC F
    (length_mul_le_sumOver (fun i _ => hFloor i)) (Nat.le_refl _)⟩

end CosmicCovenant.Network

namespace CosmicCovenant.FFI

@[deprecated "use `guardToolCallSpec_iff`" (since := "2026-12-28")]
theorem guardToolCallSpec_nash {W : Type} [MachineWord W]
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : W)
    (hOk : guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max
      xi_max gamma = true) :
    CosmicCovenant.payoff .Defect .Care
        (MachineWord.toNat b) (MachineWord.toNat s) (MachineWord.toNat p) ≤
      CosmicCovenant.payoff .Care .Care
        (MachineWord.toNat b) (MachineWord.toNat s) (MachineWord.toNat p) :=
  CosmicCovenant.care_payoff_ge ((guardToolCallSpec_iff _ _ _ _ _ _ _ _ _ _ _).1 hOk).2.2.2.1 .Care

@[deprecated "use `guardToolCallSpec_iff`" (since := "2026-12-28")]
theorem ccpGuardToolCall_nash
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : USize)
    (hOk : ccpGuardToolCall current_f current_harm impact_delta shock b s p f_min h_max
      xi_max gamma = true) :
    CosmicCovenant.payoff .Defect .Care b.toNat s.toNat p.toNat ≤
      CosmicCovenant.payoff .Care .Care b.toNat s.toNat p.toNat :=
  CosmicCovenant.care_payoff_ge ((guardToolCallSpec_iff _ _ _ _ _ _ _ _ _ _ _).1 hOk).2.2.2.1 .Care

@[deprecated "use `routeShockStep_toNat`" (since := "2026-12-28")]
theorem routeAidSpec_eq_mutualAidStep {W : Type} [MachineWord W] {ι : Type u} [DecidableEq ι]
    (u v : ι) (hNe : u ≠ v) (F : ι → W) (shock f_min gamma : W)
    (hFloor : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i))
    (hHeal : MachineWord.toNat shock ≤ MachineWord.toNat gamma) :
    MachineWord.toNat (routeAidSpec (F u) (F v) shock f_min gamma) =
      CosmicCovenant.Network.mutualAidStep
        (MachineWord.toNat f_min) (fun i => MachineWord.toNat (F i)) u v v := by
  have h := congrFun (routeShockStep_toNat f_min shock gamma F hNe) v
  rw [CosmicCovenant.Network.mutualAidShockStep_eq_of_healed _ _ _
    (fun i => MachineWord.toNat (F i)) u v (hFloor v) hHeal] at h
  rw [← h]
  unfold routeShockStep
  rw [if_neg' (fun e => hNe e.symm), if_pos' rfl]

@[deprecated "use `guardToolCallSpec_iff`" (since := "2026-11-30")]
theorem guardToolCallSpec_implies_core_nash {W : Type} [MachineWord W]
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : W)
    (hOk : guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max
      xi_max gamma = true) :
    CosmicCovenant.payoff .Defect .Care
        (MachineWord.toNat b) (MachineWord.toNat s) (MachineWord.toNat p) ≤
      CosmicCovenant.payoff .Care .Care
        (MachineWord.toNat b) (MachineWord.toNat s) (MachineWord.toNat p) :=
  CosmicCovenant.care_payoff_ge ((guardToolCallSpec_iff _ _ _ _ _ _ _ _ _ _ _).1 hOk).2.2.2.1 .Care

@[deprecated "use `routeAidSpec_floor`" (since := "2026-11-30")]
theorem routeAidSpec_dignity_floor {W : Type} [MachineWord W]
    (donor_f recipient_f shock f_min gamma : W) :
    MachineWord.toNat f_min ≤
      MachineWord.toNat (routeAidSpec donor_f recipient_f shock f_min gamma) :=
  routeAidSpec_floor donor_f recipient_f shock f_min gamma

@[deprecated "use `routeAid_pair_total`" (since := "2026-11-30")]
theorem ffi_sanctuary_pair_conservation {W : Type} [MachineWord W]
    (donor_f recipient_f shock f_min gamma : W)
    (hRecFloor : MachineWord.toNat f_min ≤ MachineWord.toNat recipient_f)
    (hHeal     : MachineWord.toNat shock ≤ MachineWord.toNat gamma) :
    MachineWord.toNat (routeAidDonorSpec donor_f recipient_f f_min) +
        MachineWord.toNat (routeAidSpec donor_f recipient_f shock f_min gamma) =
      MachineWord.toNat donor_f + MachineWord.toNat recipient_f :=
  routeAid_pair_total donor_f recipient_f shock f_min gamma hRecFloor hHeal

@[deprecated "use `routeAidSpec_floor`, `routeShockStep_toNat`"
  (since := "2026-11-30")]
theorem ffi_guarded_sanctuary_aid_preserves_floor {W : Type} [MachineWord W]
    {ι : Type u} [DecidableEq ι]
    (u v : ι) (hNe : u ≠ v) (F : ι → W) (shock f_min gamma : W)
    (hFloor : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i))
    (hHeal : MachineWord.toNat shock ≤ MachineWord.toNat gamma) :
    MachineWord.toNat f_min ≤ MachineWord.toNat (routeAidSpec (F u) (F v) shock f_min gamma) ∧
      MachineWord.toNat (routeAidSpec (F u) (F v) shock f_min gamma) =
        CosmicCovenant.Network.mutualAidStep
          (MachineWord.toNat f_min) (fun i => MachineWord.toNat (F i)) u v v := by
  refine ⟨routeAidSpec_floor _ _ _ _ _, ?_⟩
  have h := congrFun (routeShockStep_toNat f_min shock gamma F hNe) v
  rw [CosmicCovenant.Network.mutualAidShockStep_eq_of_healed _ _ _
    (fun i => MachineWord.toNat (F i)) u v (hFloor v) hHeal] at h
  rw [← h]
  unfold routeShockStep
  rw [if_neg' (fun e => hNe e.symm), if_pos' rfl]

@[deprecated "use `ccpRouteAid_pair_total`" (since := "2026-11-30")]
theorem ccp_pair_conservation (donor_f recipient_f shock f_min gamma : USize)
    (hRecFloor : f_min.toNat ≤ recipient_f.toNat) (hHeal : shock.toNat ≤ gamma.toNat) :
    (ccpRouteAidDonor donor_f recipient_f f_min).toNat +
        (ccpRouteAid donor_f recipient_f shock f_min gamma).toNat =
      donor_f.toNat + recipient_f.toNat :=
  ccpRouteAid_pair_total donor_f recipient_f shock f_min gamma hRecFloor hHeal

@[deprecated "use `guardToolCallSpec_iff`" (since := "2026-11-30")]
theorem ccpGuardToolCall_sound
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : USize)
    (hOk : ccpGuardToolCall current_f current_harm impact_delta shock b s p f_min h_max
      xi_max gamma = true) :
    CosmicCovenant.payoff .Defect .Care b.toNat s.toNat p.toNat ≤
      CosmicCovenant.payoff .Care .Care b.toNat s.toNat p.toNat :=
  CosmicCovenant.care_payoff_ge ((guardToolCallSpec_iff _ _ _ _ _ _ _ _ _ _ _).1 hOk).2.2.2.1 .Care

end CosmicCovenant.FFI
