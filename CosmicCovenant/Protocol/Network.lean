import CosmicCovenant.Abstract.Spread
import CosmicCovenant.Protocol.Game

/-!
# Network: populations, mutual aid, schedules and shocks (protocol vocabulary)

Every definition is an abbreviation of an `Abstract` object and every theorem a short
corollary. Naming convention: `<operation>_<property>`, one fact per lemma
(`_totalMass`, `_floor`, `_systemEnergy_le`, …). Former names are kept as deprecated aliases
in `CosmicCovenant.Compat`.
-/

universe u

namespace CosmicCovenant.Network

open CosmicCovenant CosmicCovenant.Algebra CosmicCovenant.Abstract

/-- A duplicate-free list of indices. -/
structure Population (ι : Type u) [DecidableEq ι] where
  agents : List ι
  nodup  : agents.Nodup

section Defs

variable {ι : Type u} [DecidableEq ι]

abbrev totalMass (P : Population ι) (F : ι → Nat) : Nat := sumOver P.agents F

abbrev systemEnergy (P : Population ι) (F : ι → Nat) : Nat := sqSumOver P.agents F

abbrev transfer (F : ι → Nat) (u v : ι) (δ : Nat) : ι → Nat := shift F u v δ

abbrev deltaVec (idx : ι) (val : Nat) : ι → Nat := indicator idx val

abbrev mutualAidStep (f_min : Nat) (F : ι → Nat) (u v : ι) : ι → Nat :=
  guardedShift f_min F u v

abbrev mutualAidShockStep (f_min shock gamma : Nat) (F : ι → Nat) (u v : ι) : ι → Nat :=
  perturbedShift f_min shock gamma F u v

abbrev ValidSchedule (P : Population ι) (sched : List (ι × ι)) : Prop :=
  Supported P.agents sched

abbrev scheduleStep (f_min : Nat) : List (ι × ι) → (ι → Nat) → (ι → Nat) :=
  sweep f_min

abbrev iteratedScheduleStep (f_min : Nat) (sched : List (ι × ι)) :
    Nat → (ι → Nat) → (ι → Nat) :=
  iter (scheduleStep f_min sched)

abbrev IsScheduleFixedPoint (f_min : Nat) (sched : List (ι × ι)) (F : ι → Nat) : Prop :=
  scheduleStep f_min sched F = F

end Defs

section Theorems

variable {ι : Type u} [DecidableEq ι]

/-! ### Observer independence of aggregates -/

theorem totalMass_perm (P Q : Population ι) (hPerm : P.agents.Perm Q.agents) (F : ι → Nat) :
    totalMass P F = totalMass Q F :=
  sumOver_perm hPerm F

theorem systemEnergy_perm (P Q : Population ι) (hPerm : P.agents.Perm Q.agents)
    (F : ι → Nat) : systemEnergy P F = systemEnergy Q F :=
  sqSumOver_perm hPerm F

/-! ### Transfers -/

theorem sumOver_deltaVec (P : Population ι) {idx : ι} (hMem : idx ∈ P.agents) (val : Nat) :
    sumOver P.agents (deltaVec idx val) = val :=
  sumOver_indicator P.nodup hMem val

theorem transfer_totalMass (P : Population ι) (F : ι → Nat) {u v : ι} (hu : u ∈ P.agents)
    (hv : v ∈ P.agents) (hNe : u ≠ v) {δ : Nat} (hLe : δ ≤ F u) :
    totalMass P (transfer F u v δ) = totalMass P F :=
  sumOver_shift P.nodup F hu hv hNe hLe

theorem transfer_floor (F : ι → Nat) (f_min : Nat) (hFloor : ∀ i, f_min ≤ F i)
    (u v : ι) {δ : Nat} (hSafe : δ ≤ F u - f_min) :
    ∀ k, f_min ≤ transfer F u v δ k :=
  shift_lower_bound F f_min hFloor u v hSafe

theorem transfer_systemEnergy_lt (P : Population ι) (F : ι → Nat) {u v : ι}
    (hu : u ∈ P.agents) (hv : v ∈ P.agents) (hNe : u ≠ v) {δ : Nat} (hPos : 0 < δ)
    (hBound : 2 * δ ≤ F u - F v) :
    systemEnergy P (transfer F u v δ) < systemEnergy P F :=
  sqSumOver_shift_lt P.nodup F hu hv hNe hPos hBound

/-! ### Mutual aid -/

/-- The mutual-aid step agrees exactly with the guarded form stated in RFC-0001. -/
theorem mutualAidStep_spec (f_min : Nat) (F : ι → Nat) (u v : ι) :
    mutualAidStep f_min F u v =
      if u ≠ v ∧ F v + 2 ≤ F u then transfer F u v (min (F u - f_min) ((F u - F v) / 2))
      else F := by
  show guardedShift f_min F u v = _
  unfold guardedShift shiftAmount halfGap
  by_cases hCond : u ≠ v ∧ F v + 2 ≤ F u
  · rw [if_pos' hCond, if_pos' hCond.2]
  · rw [if_neg' hCond]
    by_cases huv : u = v
    · subst huv
      rw [if_neg' (show ¬(F u + 2 ≤ F u) by omega), Nat.min_zero, shift_zero]
    · rw [if_neg' (fun h => hCond ⟨huv, h⟩), Nat.min_zero, shift_zero]

theorem mutualAidStep_totalMass (P : Population ι) (f_min : Nat) (F : ι → Nat) {u v : ι}
    (hu : u ∈ P.agents) (hv : v ∈ P.agents) :
    totalMass P (mutualAidStep f_min F u v) = totalMass P F :=
  sumOver_guardedShift P.nodup f_min F hu hv

theorem mutualAidStep_floor (f_min : Nat) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    (u v : ι) : ∀ i, f_min ≤ mutualAidStep f_min F u v i :=
  guardedShift_lower_bound f_min F hFloor u v

theorem mutualAidStep_systemEnergy_le (P : Population ι) (f_min : Nat) (F : ι → Nat)
    {u v : ι} (hu : u ∈ P.agents) (hv : v ∈ P.agents) :
    systemEnergy P (mutualAidStep f_min F u v) ≤ systemEnergy P F :=
  sqSumOver_guardedShift_le P.nodup f_min F hu hv

theorem mutualAidShockStep_floor (f_min shock gamma : Nat) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) (u v : ι) :
    ∀ i, f_min ≤ mutualAidShockStep f_min shock gamma F u v i :=
  perturbedShift_lower_bound f_min shock gamma F hFloor u v

/-- A shock no larger than the sanctuary buffer leaves pure mutual aid. -/
theorem mutualAidShockStep_eq_of_healed (f_min shock gamma : Nat) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) (u v : ι) (hHeal : shock ≤ gamma) :
    mutualAidShockStep f_min shock gamma F u v = mutualAidStep f_min F u v :=
  perturbedShift_eq_of_le f_min shock gamma F hFloor u v hHeal

/-- **Sanctuary resilience.** If harm and shock are within their bounds `eta`, `xi_max` and the
    buffer covers both (`xi_max + eta ≤ gamma`), then the combined disturbance `harm + shock`
    leaves pure mutual aid. This connects `sanctuary_shock_healing` to the dynamics. -/
theorem mutualAidShockStep_eq_of_resilience (f_min : Nat) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) (u v : ι) {harm shock xi_max eta gamma : Nat}
    (hHarm : harm ≤ eta) (hShock : shock ≤ xi_max) (hResilience : xi_max + eta ≤ gamma) :
    mutualAidShockStep f_min (harm + shock) gamma F u v = mutualAidStep f_min F u v :=
  mutualAidShockStep_eq_of_healed f_min (harm + shock) gamma F hFloor u v
    (Nat.le_of_sub_eq_zero (sanctuary_shock_healing hHarm hShock hResilience))

/-! ### Schedules -/

theorem scheduleStep_totalMass (P : Population ι) (f_min : Nat) (sched : List (ι × ι))
    (hValid : ValidSchedule P sched) (F : ι → Nat) :
    totalMass P (scheduleStep f_min sched F) = totalMass P F :=
  sweep_sumOver P.nodup f_min sched hValid F

theorem scheduleStep_floor (f_min : Nat) (sched : List (ι × ι)) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) : ∀ i, f_min ≤ scheduleStep f_min sched F i :=
  sweep_lower_bound f_min sched F hFloor

theorem scheduleStep_systemEnergy_le (P : Population ι) (f_min : Nat) (sched : List (ι × ι))
    (hValid : ValidSchedule P sched) (F : ι → Nat) :
    systemEnergy P (scheduleStep f_min sched F) ≤ systemEnergy P F :=
  sweep_sqSumOver_le P.nodup f_min sched hValid F

theorem iteratedScheduleStep_totalMass (P : Population ι) (f_min : Nat) (sched : List (ι × ι))
    (hValid : ValidSchedule P sched) (epochs : Nat) (F : ι → Nat) :
    totalMass P (iteratedScheduleStep f_min sched epochs F) = totalMass P F :=
  iter_conserves _ (sumOver P.agents) (sweep_sumOver P.nodup f_min sched hValid) epochs F

theorem iteratedScheduleStep_floor (f_min : Nat) (sched : List (ι × ι)) (epochs : Nat)
    (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    ∀ i, f_min ≤ iteratedScheduleStep f_min sched epochs F i :=
  iter_preserves _ (fun G => ∀ i, f_min ≤ G i) (sweep_lower_bound f_min sched) epochs F hFloor

theorem iteratedScheduleStep_systemEnergy_le (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (epochs : Nat) (F : ι → Nat) :
    systemEnergy P (iteratedScheduleStep f_min sched epochs F) ≤ systemEnergy P F :=
  iter_antitone _ (sqSumOver P.agents) (sweep_sqSumOver_le P.nodup f_min sched hValid) epochs F

theorem scheduleStep_systemEnergy_lt_or_fixed (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat) :
    systemEnergy P (scheduleStep f_min sched F) < systemEnergy P F ∨
      IsScheduleFixedPoint f_min sched F :=
  sweep_lt_or_eq P.nodup f_min sched hValid F

theorem iteratedScheduleStep_succ (f_min : Nat) (sched : List (ι × ι)) (epochs : Nat)
    (F : ι → Nat) :
    iteratedScheduleStep f_min sched (epochs + 1) F =
      scheduleStep f_min sched (iteratedScheduleStep f_min sched epochs F) :=
  iter_succ' _ epochs F

theorem iteratedScheduleStep_of_fixed (f_min : Nat) (sched : List (ι × ι)) (F : ι → Nat)
    (hFix : IsScheduleFixedPoint f_min sched F) (k : Nat) :
    iteratedScheduleStep f_min sched k F = F :=
  iter_fixed _ hFix k

/-- Fixed points are exactly the floor-respecting states with `F u ≤ F v + 1` on every route. -/
theorem scheduleStep_fixed_iff_balanced (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) :
    IsScheduleFixedPoint f_min sched F ↔ ∀ e ∈ sched, F e.1 ≤ F e.2 + 1 :=
  sweep_eq_self_iff_balanced P.nodup f_min sched hValid F hFloor

/-- Convergence within `systemEnergy P F` epochs. -/
theorem iteratedScheduleStep_converges (P : Population ι) (f_min : Nat) (sched : List (ι × ι))
    (hValid : ValidSchedule P sched) (bound : Nat) (F : ι → Nat)
    (hBound : systemEnergy P F ≤ bound) :
    ∃ k ≤ bound, IsScheduleFixedPoint f_min sched (iteratedScheduleStep f_min sched k F) :=
  sweep_stabilises P.nodup f_min sched hValid bound F hBound

/-- Convergence within `systemEnergy P F / 2` epochs. -/
theorem iteratedScheduleStep_converges_half (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat) :
    ∃ k ≤ systemEnergy P F / 2,
      IsScheduleFixedPoint f_min sched (iteratedScheduleStep f_min sched k F) :=
  sweep_stabilises_half P.nodup f_min sched hValid F

/-- Convergence within half the excess energy `(Σ F² − (Σ F)² / |P|) / 2` epochs. -/
theorem iteratedScheduleStep_converges_excess (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat) :
    ∃ k ≤ excessPotential P.agents F / 2,
      IsScheduleFixedPoint f_min sched (iteratedScheduleStep f_min sched k F) :=
  sweep_stabilises_excess P.nodup f_min sched hValid F

/-- Within `systemEnergy P F / 2` epochs every route is balanced to within one unit. -/
theorem iteratedScheduleStep_reaches_balanced (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) :
    ∃ k ≤ systemEnergy P F / 2, ∀ e ∈ sched,
      iteratedScheduleStep f_min sched k F e.1 ≤ iteratedScheduleStep f_min sched k F e.2 + 1 :=
  sweep_reaches_balanced P.nodup f_min sched hValid F hFloor

/-- If any two agents are joined by a two-way route walk of length `≤ D`, then within
    `systemEnergy P F / 2` epochs all agents are within `D` of each other. -/
theorem iteratedScheduleStep_reaches_spread_le (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat)
    (hFloor : ∀ i, f_min ≤ F i) (D : Nat)
    (hconn : ∀ i ∈ P.agents, ∀ k ∈ P.agents, ∃ n, n ≤ D ∧ Walk sched i k n) :
    ∃ k ≤ systemEnergy P F / 2, ∀ i ∈ P.agents, ∀ j ∈ P.agents,
      iteratedScheduleStep f_min sched k F i ≤ iteratedScheduleStep f_min sched k F j + D :=
  sweep_reaches_spread_le P.nodup f_min sched hValid F hFloor D hconn

end Theorems

/-! ### Shock streams -/

/-- Shock event paired with a mutual-aid route. -/
structure ShockEvent (ι : Type u) where
  donor     : ι
  recipient : ι
  shock     : Nat
  gamma     : Nat

def shockStreamStep {ι : Type u} [DecidableEq ι] (f_min : Nat) :
    List (ShockEvent ι) → (ι → Nat) → (ι → Nat)
  | [], F => F
  | ev :: rest, F =>
      shockStreamStep f_min rest
        (mutualAidShockStep f_min ev.shock ev.gamma F ev.donor ev.recipient)

/-- Total net shock `Σ (shock − gamma)` of a stream. -/
def totalNetShock {ι : Type u} : List (ShockEvent ι) → Nat
  | [] => 0
  | ev :: rest => (ev.shock - ev.gamma) + totalNetShock rest

theorem shockStreamStep_floor {ι : Type u} [DecidableEq ι] (f_min : Nat) :
    ∀ (events : List (ShockEvent ι)) (F : ι → Nat),
      (∀ i, f_min ≤ F i) → ∀ i, f_min ≤ shockStreamStep f_min events F i
  | [], _, hFloor => hFloor
  | ev :: rest, F, hFloor =>
      shockStreamStep_floor f_min rest _
        (perturbedShift_lower_bound f_min ev.shock ev.gamma F hFloor ev.donor ev.recipient)

theorem shockStreamStep_eq_scheduleStep_of_healed {ι : Type u} [DecidableEq ι] (f_min : Nat) :
    ∀ (events : List (ShockEvent ι)) (F : ι → Nat),
      (∀ i, f_min ≤ F i) →
      (∀ ev ∈ events, ev.shock ≤ ev.gamma) →
      shockStreamStep f_min events F =
        scheduleStep f_min (events.map (fun ev => (ev.donor, ev.recipient))) F
  | [], _, _, _ => rfl
  | ev :: rest, F, hFloor, hAllHeal => by
      show shockStreamStep f_min rest
          (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient) =
        sweep f_min (rest.map (fun ev => (ev.donor, ev.recipient)))
          (guardedShift f_min F ev.donor ev.recipient)
      rw [perturbedShift_eq_of_le f_min ev.shock ev.gamma F hFloor ev.donor ev.recipient
        (hAllHeal ev (List.mem_cons.mpr (Or.inl rfl)))]
      exact shockStreamStep_eq_scheduleStep_of_healed f_min rest _
        (guardedShift_lower_bound f_min F hFloor ev.donor ev.recipient)
        (fun e he => hAllHeal e (List.mem_cons.mpr (Or.inr he)))

private theorem shockStreamStep_totalMass_aux {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) :
    ∀ (events : List (ShockEvent ι)) (F : ι → Nat), (∀ i, f_min ≤ F i) →
      (∀ ev ∈ events, ev.donor ∈ P.agents ∧ ev.recipient ∈ P.agents) →
      totalMass P (shockStreamStep f_min events F) ≤ totalMass P F ∧
        totalMass P F ≤ totalMass P (shockStreamStep f_min events F) + totalNetShock events
  | [], _, _, _ => ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  | ev :: rest, F, hFloor, hRoutes => by
      have hr := hRoutes ev (List.mem_cons.mpr (Or.inl rfl))
      have h1 := sumOver_perturbedShift_le f_min ev.shock ev.gamma F hFloor P.nodup hr.1 hr.2
      have h2 := sumOver_le_perturbedShift_add f_min ev.shock ev.gamma F hFloor P.nodup hr.1 hr.2
      have hRest : sumOver P.agents (shockStreamStep f_min rest
            (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient)) ≤
            sumOver P.agents (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient) ∧
          sumOver P.agents (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient) ≤
            sumOver P.agents (shockStreamStep f_min rest
              (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient)) +
              totalNetShock rest :=
        shockStreamStep_totalMass_aux P f_min rest _
          (perturbedShift_lower_bound f_min ev.shock ev.gamma F hFloor ev.donor ev.recipient)
          (fun e he => hRoutes e (List.mem_cons.mpr (Or.inr he)))
      obtain ⟨h3, h4⟩ := hRest
      show sumOver P.agents (shockStreamStep f_min rest
            (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient)) ≤
            sumOver P.agents F ∧
          sumOver P.agents F ≤ sumOver P.agents (shockStreamStep f_min rest
            (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient)) +
            ((ev.shock - ev.gamma) + totalNetShock rest)
      exact ⟨by omega, by omega⟩

/-- A shock stream never increases total mass. -/
theorem shockStreamStep_totalMass_le {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) (events : List (ShockEvent ι)) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    (hRoutes : ∀ ev ∈ events, ev.donor ∈ P.agents ∧ ev.recipient ∈ P.agents) :
    totalMass P (shockStreamStep f_min events F) ≤ totalMass P F :=
  (shockStreamStep_totalMass_aux P f_min events F hFloor hRoutes).1

/-- A shock stream removes at most its total net shock. -/
theorem totalMass_le_shockStreamStep_add {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) (events : List (ShockEvent ι)) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    (hRoutes : ∀ ev ∈ events, ev.donor ∈ P.agents ∧ ev.recipient ∈ P.agents) :
    totalMass P F ≤ totalMass P (shockStreamStep f_min events F) + totalNetShock events :=
  (shockStreamStep_totalMass_aux P f_min events F hFloor hRoutes).2

/-! ### Canonical populations -/

/-- Every element of `Fin n`, in increasing order. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

theorem finList_nodup : (n : Nat) → (finList n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [finList, List.nodup_cons]
      refine ⟨fun h => ?_,
        (finList_nodup n).map Fin.succ (fun _ _ h e => h (Fin.succ_inj.mp e))⟩
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i hi

theorem mem_finList : (n : Nat) → (i : Fin n) → i ∈ finList n
  | n + 1, i => by
      rw [finList]
      refine Fin.cases ?_ (fun j => ?_) i
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j, mem_finList n j, rfl⟩))

/-- Canonical population on `Fin n`: every index exactly once. -/
def finPopulation (n : Nat) : Population (Fin n) where
  agents := finList n
  nodup  := finList_nodup n

end CosmicCovenant.Network
