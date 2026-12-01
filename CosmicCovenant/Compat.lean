import CosmicCovenant.Protocol.FFI
import CosmicCovenant.Protocol.Codec

/-!
# Deprecated names

Names used by earlier releases, kept with their original statements so existing code still
compiles (with a deprecation warning pointing at the replacement).
-/

universe u

namespace CosmicCovenant.Abstract

@[deprecated "use `sumOver_perturbedShift_le`" (since := "2026-11-30")]
theorem sumOver_perturbedShift_bounds {ι : Type u} [DecidableEq ι] {L : List ι} (hL : L.Nodup)
    (c e b : Nat) (f : ι → Nat) (hf : ∀ i, c ≤ f i) {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (perturbedShift c e b f u v) ≤ sumOver L f ∧
      sumOver L f ≤ sumOver L (perturbedShift c e b f u v) + (e - b) :=
  ⟨sumOver_perturbedShift_le c e b f hf hL hu hv,
    sumOver_le_perturbedShift_add c e b f hf hL hu hv⟩

end CosmicCovenant.Abstract

namespace CosmicCovenant.Network

open CosmicCovenant.Algebra CosmicCovenant.Abstract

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
  transfer_floor F f_min hFloor u v hSafe

@[deprecated "use `transfer_systemEnergy_lt`" (since := "2026-11-30")]
theorem network_arbitrary_descent {ι : Type u} [DecidableEq ι] (P : Population ι)
    (F : ι → Nat) {u v : ι} (hu : u ∈ P.agents) (hv : v ∈ P.agents)
    (hNe : u ≠ v) (δ : Nat) (hPos : 0 < δ) (hBound : 2 * δ ≤ F u - F v) :
    systemEnergy P (transfer F u v δ) < systemEnergy P F :=
  transfer_systemEnergy_lt P F hu hv hNe hPos hBound

@[deprecated "use `mutualAidStep_totalMass`" (since := "2026-11-30")]
theorem mutualAidStep_invariants {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    {u v : ι} (hu : u ∈ P.agents) (hv : v ∈ P.agents) :
    totalMass P (mutualAidStep f_min F u v) = totalMass P F ∧
      (∀ i, f_min ≤ mutualAidStep f_min F u v i) ∧
      systemEnergy P (mutualAidStep f_min F u v) ≤ systemEnergy P F :=
  ⟨mutualAidStep_totalMass P f_min F hu hv, mutualAidStep_floor f_min F hFloor u v,
    mutualAidStep_systemEnergy_le P f_min F hu hv⟩

@[deprecated "use `mutualAidShockStep_floor`" (since := "2026-11-30")]
theorem mutualAidShockStep_dignity_and_sanctuary {ι : Type u} [DecidableEq ι]
    (f_min shock gamma : Nat) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) (u v : ι) :
    (∀ i, f_min ≤ mutualAidShockStep f_min shock gamma F u v i) ∧
      (shock ≤ gamma →
        mutualAidShockStep f_min shock gamma F u v = mutualAidStep f_min F u v) :=
  ⟨mutualAidShockStep_floor f_min shock gamma F hFloor u v,
    mutualAidShockStep_eq_of_healed f_min shock gamma F hFloor u v⟩

@[deprecated "use `scheduleStep_totalMass`" (since := "2026-11-30")]
theorem scheduleStep_invariants {ι : Type u} [DecidableEq ι] (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) :
    totalMass P (scheduleStep f_min sched F) = totalMass P F ∧
      (∀ i, f_min ≤ scheduleStep f_min sched F i) ∧
      systemEnergy P (scheduleStep f_min sched F) ≤ systemEnergy P F :=
  ⟨scheduleStep_totalMass P f_min sched hValid F, scheduleStep_floor f_min sched F hFloor,
    scheduleStep_systemEnergy_le P f_min sched hValid F⟩

@[deprecated "use `iteratedScheduleStep_totalMass`" (since := "2026-11-30")]
theorem iteratedScheduleStep_invariants {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (epochs : Nat) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    totalMass P (iteratedScheduleStep f_min sched epochs F) = totalMass P F ∧
      (∀ i, f_min ≤ iteratedScheduleStep f_min sched epochs F i) ∧
      systemEnergy P (iteratedScheduleStep f_min sched epochs F) ≤ systemEnergy P F :=
  ⟨iteratedScheduleStep_totalMass P f_min sched hValid epochs F,
    iteratedScheduleStep_floor f_min sched epochs F hFloor,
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
    (P : Population ι) (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    IsScheduleFixedPoint f_min sched F ↔ ∀ e ∈ sched, F e.1 ≤ F e.2 + 1 :=
  scheduleStep_fixed_iff_balanced P f_min sched hValid F hFloor

@[deprecated "use `shockStreamStep_floor`" (since := "2026-11-30")]
theorem shockStreamStep_dignity_invariant {ι : Type u} [DecidableEq ι] (f_min : Nat)
    (events : List (ShockEvent ι)) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    ∀ i, f_min ≤ shockStreamStep f_min events F i :=
  shockStreamStep_floor f_min events F hFloor

@[deprecated "use `shockStreamStep_eq_scheduleStep_of_healed`" (since := "2026-11-30")]
theorem shockStreamStep_sanctuary_equivalence {ι : Type u} [DecidableEq ι] (f_min : Nat)
    (events : List (ShockEvent ι)) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    (hAllHeal : ∀ ev ∈ events, ev.shock ≤ ev.gamma) :
    shockStreamStep f_min events F =
      scheduleStep f_min (events.map (fun ev => (ev.donor, ev.recipient))) F :=
  shockStreamStep_eq_scheduleStep_of_healed f_min events F hFloor hAllHeal

@[deprecated "use `shockStreamStep_totalMass_le`" (since := "2026-11-30")]
theorem shockStreamStep_mass_bounds {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) (events : List (ShockEvent ι)) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    (hRoutes : ∀ ev ∈ events, ev.donor ∈ P.agents ∧ ev.recipient ∈ P.agents) :
    totalMass P (shockStreamStep f_min events F) ≤ totalMass P F ∧
      totalMass P F ≤ totalMass P (shockStreamStep f_min events F) + totalNetShock events :=
  ⟨shockStreamStep_totalMass_le P f_min events F hFloor hRoutes,
    totalMass_le_shockStreamStep_add P f_min events F hFloor hRoutes⟩

end CosmicCovenant.Network

namespace CosmicCovenant.FFI

@[deprecated "use `guardToolCallSpec_nash`" (since := "2026-11-30")]
theorem guardToolCallSpec_implies_core_nash {W : Type} [MachineWord W]
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : W)
    (hOk : guardToolCallSpec current_f current_harm impact_delta shock b s p f_min h_max
      xi_max gamma = true) :
    CosmicCovenant.payoff .Defect .Care
        (MachineWord.toNat b) (MachineWord.toNat s) (MachineWord.toNat p) ≤
      CosmicCovenant.payoff .Care .Care
        (MachineWord.toNat b) (MachineWord.toNat s) (MachineWord.toNat p) :=
  guardToolCallSpec_nash _ _ _ _ _ _ _ _ _ _ _ hOk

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

@[deprecated "use `routeAidSpec_eq_mutualAidStep`" (since := "2026-11-30")]
theorem ffi_guarded_sanctuary_aid_preserves_floor {W : Type} [MachineWord W]
    {ι : Type u} [DecidableEq ι]
    (u v : ι) (hNe : u ≠ v) (F : ι → W) (shock f_min gamma : W)
    (hFloor : ∀ i, MachineWord.toNat f_min ≤ MachineWord.toNat (F i))
    (hHeal : MachineWord.toNat shock ≤ MachineWord.toNat gamma) :
    MachineWord.toNat f_min ≤ MachineWord.toNat (routeAidSpec (F u) (F v) shock f_min gamma) ∧
      MachineWord.toNat (routeAidSpec (F u) (F v) shock f_min gamma) =
        CosmicCovenant.Network.mutualAidStep
          (MachineWord.toNat f_min) (fun i => MachineWord.toNat (F i)) u v v :=
  ⟨routeAidSpec_floor _ _ _ _ _,
    routeAidSpec_eq_mutualAidStep u v hNe F shock f_min gamma hFloor hHeal⟩

@[deprecated "use `ccpRouteAid_pair_total`" (since := "2026-11-30")]
theorem ccp_pair_conservation (donor_f recipient_f shock f_min gamma : USize)
    (hRecFloor : f_min.toNat ≤ recipient_f.toNat) (hHeal : shock.toNat ≤ gamma.toNat) :
    (ccpRouteAidDonor donor_f recipient_f f_min).toNat +
        (ccpRouteAid donor_f recipient_f shock f_min gamma).toNat =
      donor_f.toNat + recipient_f.toNat :=
  ccpRouteAid_pair_total donor_f recipient_f shock f_min gamma hRecFloor hHeal

@[deprecated "use `ccpGuardToolCall_nash`" (since := "2026-11-30")]
theorem ccpGuardToolCall_sound
    (current_f current_harm impact_delta shock b s p f_min h_max xi_max gamma : USize)
    (hOk : ccpGuardToolCall current_f current_harm impact_delta shock b s p f_min h_max
      xi_max gamma = true) :
    CosmicCovenant.payoff .Defect .Care b.toNat s.toNat p.toNat ≤
      CosmicCovenant.payoff .Care .Care b.toNat s.toNat p.toNat :=
  ccpGuardToolCall_nash _ _ _ _ _ _ _ _ _ _ _ hOk

end CosmicCovenant.FFI
