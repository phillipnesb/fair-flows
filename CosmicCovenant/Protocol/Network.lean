import CosmicCovenant.Abstract.Spread
import CosmicCovenant.Protocol.Game

/-!
# Network: populations, mutual aid, schedules and shocks

The results of Part I on sharing, in the words of a group of agents who help each other. Apart from
populations and shock streams, the definitions are other names for objects of Part I, and the
theorems are short corollaries. Theorems are named `<operation>_<property>` (`_totalMass`, `_floor`,
`_systemEnergy_le`, ...). Former names are in `CosmicCovenant.Compat`.

* **Mutual aid.** The giver hands over half the gap, rounded down, but never so much that it falls
  below `f_min`. The total is kept, an agent at or above `f_min` stays there, and repeated passes
  over a schedule settle (`iteratedScheduleStep_settled`).
* **Shocks.** After the move the receiver loses what the buffer `gamma` does not cover of the shock,
  but the step never leaves it below `f_min`: the rest of the loss is cut off by definition, so the
  floor under shocks is a property of the definition and not a result about large shocks. For the
  same reason a receiver that is still below `f_min` after the move is lifted to it, by units that
  nobody gives; `Abstract.sumOver_perturbedShift` is the full account.
* **A buffer is not a reserve.** In `shockStreamStep` each event brings its own buffer, full again
  whatever came before. When every receiver starts at or above the floor, a single reserve that is
  used up as it pays (`drainStream`) hides the shocks if it covers their sum
  (`drainStream_eq_scheduleStep`); to cover the largest is not enough. If
  every receiver starts above the floor it hides them only then
  (`drainStream_eq_scheduleStep_iff`). A receiver at the floor has nothing to lose.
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

/-! ### The order in which agents are listed does not matter -/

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

theorem transfer_floor (F : ι → Nat) (f_min : Nat) (u v : ι) {δ : Nat} (hSafe : δ ≤ F u - f_min)
    (k : ι) : min f_min (F k) ≤ transfer F u v δ k :=
  shift_floor F f_min u v hSafe k

/-- A positive transfer smaller than the gap lowers the energy (a Pigou-Dalton transfer). -/
theorem transfer_systemEnergy_lt (P : Population ι) (F : ι → Nat) {u v : ι}
    (hu : u ∈ P.agents) (hv : v ∈ P.agents) {δ : Nat} (hPos : 0 < δ) (hBound : δ < F u - F v) :
    systemEnergy P (transfer F u v δ) < systemEnergy P F := by
  have h := sqSumOver_shift_drop P.nodup F hu hv hPos hBound
  show sqSumOver P.agents (shift F u v δ) < sqSumOver P.agents F
  omega

/-! ### Mutual aid -/

/-- The mutual-aid step written out: if `u ≠ v` and `u` holds at least two more than `v`, move half
    the gap, rounded down, or `u`'s surplus above the floor if that is less; otherwise change
    nothing. -/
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

theorem mutualAidStep_floor (f_min : Nat) (F : ι → Nat) (u v k : ι) :
    min f_min (F k) ≤ mutualAidStep f_min F u v k :=
  guardedShift_floor f_min F u v k

theorem mutualAidStep_systemEnergy_le (P : Population ι) (f_min : Nat) (F : ι → Nat)
    {u v : ι} (hu : u ∈ P.agents) (hv : v ∈ P.agents) :
    systemEnergy P (mutualAidStep f_min F u v) ≤ systemEnergy P F :=
  sqSumOver_guardedShift_le P.nodup f_min F hu hv

theorem mutualAidShockStep_floor (f_min shock gamma : Nat) (F : ι → Nat) (u v k : ι) :
    min f_min (F k) ≤ mutualAidShockStep f_min shock gamma F u v k :=
  perturbedShift_floor f_min shock gamma F u v k

/-- If the buffer of this step covers the shock, and the receiver is at or above the floor, the step
    is the plain mutual-aid step. -/
theorem mutualAidShockStep_eq_of_healed (f_min shock gamma : Nat) (F : ι → Nat) (u v : ι)
    (hv : f_min ≤ F v) (hHeal : shock ≤ gamma) :
    mutualAidShockStep f_min shock gamma F u v = mutualAidStep f_min F u v :=
  perturbedShift_eq_of_le f_min shock gamma F u v hv hHeal

/-- The same for a disturbance `harm + shock`, when `harm ≤ eta`, `shock ≤ xi_max` and the buffer of
    this step covers both bounds, `xi_max + eta ≤ gamma`. -/
theorem mutualAidShockStep_eq_of_resilience (f_min : Nat) (F : ι → Nat) (u v : ι)
    (hv : f_min ≤ F v) {harm shock xi_max eta gamma : Nat}
    (hHarm : harm ≤ eta) (hShock : shock ≤ xi_max) (hResilience : xi_max + eta ≤ gamma) :
    mutualAidShockStep f_min (harm + shock) gamma F u v = mutualAidStep f_min F u v :=
  mutualAidShockStep_eq_of_healed f_min (harm + shock) gamma F u v hv (by omega)

/-! ### Schedules -/

theorem scheduleStep_totalMass (P : Population ι) (f_min : Nat) (sched : List (ι × ι))
    (hValid : ValidSchedule P sched) (F : ι → Nat) :
    totalMass P (scheduleStep f_min sched F) = totalMass P F :=
  sweep_sumOver P.nodup f_min sched hValid F

theorem scheduleStep_floor (f_min : Nat) (sched : List (ι × ι)) (F : ι → Nat) (k : ι) :
    min f_min (F k) ≤ scheduleStep f_min sched F k :=
  sweep_floor f_min sched F k

theorem scheduleStep_systemEnergy_le (P : Population ι) (f_min : Nat) (sched : List (ι × ι))
    (hValid : ValidSchedule P sched) (F : ι → Nat) :
    systemEnergy P (scheduleStep f_min sched F) ≤ systemEnergy P F :=
  sweep_sqSumOver_le P.nodup f_min sched hValid F

theorem iteratedScheduleStep_totalMass (P : Population ι) (f_min : Nat) (sched : List (ι × ι))
    (hValid : ValidSchedule P sched) (epochs : Nat) (F : ι → Nat) :
    totalMass P (iteratedScheduleStep f_min sched epochs F) = totalMass P F :=
  iter_conserves _ (sumOver P.agents) (sweep_sumOver P.nodup f_min sched hValid) epochs F

/-- **The floor holds agent by agent**: after any number of passes agent `k` holds at least
    `min f_min (F k)`, whatever the others hold. So one that starts at or above the floor stays
    there, and one that starts below it never loses. -/
theorem iteratedScheduleStep_floor (f_min : Nat) (sched : List (ι × ι)) (epochs : Nat)
    (F : ι → Nat) (k : ι) : min f_min (F k) ≤ iteratedScheduleStep f_min sched epochs F k :=
  iter_sweep_floor f_min sched epochs F k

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

/-- If every scheduled receiver is at or above the floor, a pass changes nothing exactly when every
    scheduled giver holds at most one unit more than its receiver. -/
theorem scheduleStep_fixed_iff_balanced (f_min : Nat) (sched : List (ι × ι)) (F : ι → Nat)
    (hFloor : ∀ e ∈ sched, f_min ≤ F e.2) :
    IsScheduleFixedPoint f_min sched F ↔ ∀ e ∈ sched, F e.1 ≤ F e.2 + 1 :=
  sweep_eq_self_iff_balanced f_min sched F hFloor

/-- **Settling.** With `E = excessPotential`, every pass after the first `E / 2` changes nothing. No
    floor is assumed. -/
theorem iteratedScheduleStep_settled (P : Population ι) (f_min : Nat) (sched : List (ι × ι))
    (hValid : ValidSchedule P sched) (F : ι → Nat) {k : Nat}
    (hk : excessPotential P.agents F / 2 ≤ k) :
    IsScheduleFixedPoint f_min sched (iteratedScheduleStep f_min sched k F) :=
  sweep_settled_from P.nodup f_min sched hValid F hk

/-- If every agent starts at or above the floor, then from pass `E / 2` on every scheduled giver
    holds at most one unit more than its receiver. -/
theorem iteratedScheduleStep_reaches_balanced (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat)
    (hFloor : ∀ i ∈ P.agents, f_min ≤ F i) {k : Nat} (hk : excessPotential P.agents F / 2 ≤ k) :
    ∀ e ∈ sched,
      iteratedScheduleStep f_min sched k F e.1 ≤ iteratedScheduleStep f_min sched k F e.2 + 1 :=
  sweep_reaches_balanced P.nodup f_min sched hValid F hFloor hk

/-- If also any two agents are joined by a walk of at most `D` routes that the schedule has in both
    directions, then from pass `E / 2` on any two agents are within `D` of each other. -/
theorem iteratedScheduleStep_reaches_spread_le (P : Population ι) (f_min : Nat)
    (sched : List (ι × ι)) (hValid : ValidSchedule P sched) (F : ι → Nat)
    (hFloor : ∀ i ∈ P.agents, f_min ≤ F i) (D : Nat)
    (hconn : ∀ i ∈ P.agents, ∀ k ∈ P.agents, ∃ n, n ≤ D ∧ Walk sched i k n) {k : Nat}
    (hk : excessPotential P.agents F / 2 ≤ k) :
    ∀ i ∈ P.agents, ∀ j ∈ P.agents,
      iteratedScheduleStep f_min sched k F i ≤ iteratedScheduleStep f_min sched k F j + D :=
  sweep_reaches_spread_le P.nodup f_min sched hValid F hFloor D hconn hk

end Theorems

/-! ### Shock streams -/

/-- A move along one route, with a shock to the receiver and the buffer of this step. -/
structure ShockEvent (ι : Type u) where
  donor     : ι
  recipient : ι
  shock     : Nat
  gamma     : Nat

/-- The events one after another. Every event has a buffer of its own. -/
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
    ∀ (events : List (ShockEvent ι)) (F : ι → Nat) (k : ι),
      min f_min (F k) ≤ shockStreamStep f_min events F k
  | [], _, _ => Nat.min_le_right _ _
  | ev :: rest, F, k => by
      have h1 := perturbedShift_floor f_min ev.shock ev.gamma F ev.donor ev.recipient k
      have h2 := shockStreamStep_floor f_min rest
        (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient) k
      show min f_min (F k) ≤ shockStreamStep f_min rest
        (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient) k
      exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.min_le_left _ _, h1⟩) h2

/-- If every shock is covered by the buffer of its own event, and every receiver starts at or above
    the floor, the stream does what the schedule does without shocks. -/
theorem shockStreamStep_eq_scheduleStep_of_healed {ι : Type u} [DecidableEq ι] (f_min : Nat) :
    ∀ (events : List (ShockEvent ι)) (F : ι → Nat),
      (∀ ev ∈ events, f_min ≤ F ev.recipient) →
      (∀ ev ∈ events, ev.shock ≤ ev.gamma) →
      shockStreamStep f_min events F =
        scheduleStep f_min (events.map (fun ev => (ev.donor, ev.recipient))) F
  | [], _, _, _ => rfl
  | ev :: rest, F, hFloor, hAllHeal => by
      have hh := List.mem_cons.mpr (Or.inl rfl : ev = ev ∨ ev ∈ rest)
      show shockStreamStep f_min rest
          (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient) =
        sweep f_min (rest.map (fun ev => (ev.donor, ev.recipient)))
          (guardedShift f_min F ev.donor ev.recipient)
      rw [perturbedShift_eq_of_le f_min ev.shock ev.gamma F ev.donor ev.recipient (hFloor ev hh)
        (hAllHeal ev hh)]
      exact shockStreamStep_eq_scheduleStep_of_healed f_min rest _
        (fun e he => Nat.le_trans
          (Nat.le_min.mpr ⟨Nat.le_refl _, hFloor e (List.mem_cons.mpr (Or.inr he))⟩)
          (guardedShift_floor f_min F ev.donor ev.recipient e.recipient))
        (fun e he => hAllHeal e (List.mem_cons.mpr (Or.inr he)))

/-- If every agent starts at or above the floor, a shock stream never increases the total. (A
    receiver below the floor would be lifted to it.) -/
theorem shockStreamStep_totalMass_le {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) :
    ∀ (events : List (ShockEvent ι)) (F : ι → Nat), (∀ i ∈ P.agents, f_min ≤ F i) →
      (∀ ev ∈ events, ev.donor ∈ P.agents ∧ ev.recipient ∈ P.agents) →
      totalMass P (shockStreamStep f_min events F) ≤ totalMass P F
  | [], _, _, _ => Nat.le_refl _
  | ev :: rest, F, hFloor, hRoutes => by
      have hr := hRoutes ev (List.mem_cons.mpr (Or.inl rfl))
      exact Nat.le_trans
        (shockStreamStep_totalMass_le P f_min rest
          (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient)
          (fun i hi => Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, hFloor i hi⟩)
            (perturbedShift_floor f_min ev.shock ev.gamma F ev.donor ev.recipient i))
          (fun e he => hRoutes e (List.mem_cons.mpr (Or.inr he))))
        (sumOver_perturbedShift_le f_min ev.shock ev.gamma F P.nodup hr.1 hr.2 (hFloor _ hr.2))

/-- From any state, a shock stream lowers the total by at most its total net shock. -/
theorem totalMass_le_shockStreamStep_add {ι : Type u} [DecidableEq ι] (P : Population ι)
    (f_min : Nat) :
    ∀ (events : List (ShockEvent ι)) (F : ι → Nat),
      (∀ ev ∈ events, ev.donor ∈ P.agents ∧ ev.recipient ∈ P.agents) →
      totalMass P F ≤ totalMass P (shockStreamStep f_min events F) + totalNetShock events
  | [], _, _ => Nat.le_add_right _ _
  | ev :: rest, F, hRoutes => by
      have hr := hRoutes ev (List.mem_cons.mpr (Or.inl rfl))
      have h1 := sumOver_le_perturbedShift_add f_min ev.shock ev.gamma F P.nodup hr.1 hr.2
      have h2 : sumOver P.agents (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient) ≤
          sumOver P.agents (shockStreamStep f_min rest
            (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient)) +
            totalNetShock rest :=
        totalMass_le_shockStreamStep_add P f_min rest _
          (fun e he => hRoutes e (List.mem_cons.mpr (Or.inr he)))
      show sumOver P.agents F ≤ sumOver P.agents (shockStreamStep f_min rest
          (perturbedShift f_min ev.shock ev.gamma F ev.donor ev.recipient)) +
          ((ev.shock - ev.gamma) + totalNetShock rest)
      omega

/-- Moves with shocks, `(giver, receiver, shock)`, against one reserve that is used up as it pays:
    each step has what the shocks before it have left of `reserve`. -/
def drainStream {ι : Type u} [DecidableEq ι] (f_min : Nat) :
    Nat → List (ι × ι × Nat) → (ι → Nat) → (ι → Nat)
  | _, [], F => F
  | reserve, (u, v, e) :: rest, F =>
      drainStream f_min (reserve - e) rest (mutualAidShockStep f_min e reserve F u v)

/-- The sum of the shocks of such a stream. -/
def totalShock {ι : Type u} : List (ι × ι × Nat) → Nat
  | [] => 0
  | (_, _, e) :: rest => e + totalShock rest

/-- **A reserve that covers the sum of the shocks is enough**: if also every receiver starts at or
    above the floor, the stream does what the schedule does without shocks. Covering the largest
    shock is not enough; an example follows. -/
theorem drainStream_eq_scheduleStep {ι : Type u} [DecidableEq ι] (f_min : Nat) :
    ∀ (events : List (ι × ι × Nat)) (reserve : Nat) (F : ι → Nat),
      (∀ ev ∈ events, f_min ≤ F ev.2.1) → totalShock events ≤ reserve →
      drainStream f_min reserve events F =
        scheduleStep f_min (events.map (fun ev => (ev.1, ev.2.1))) F
  | [], _, _, _, _ => rfl
  | (u, v, e) :: rest, reserve, F, hFloor, hr => by
      have hr' : e + totalShock rest ≤ reserve := hr
      show drainStream f_min (reserve - e) rest (perturbedShift f_min e reserve F u v) =
        sweep f_min (rest.map (fun ev => (ev.1, ev.2.1))) (guardedShift f_min F u v)
      rw [perturbedShift_eq_of_le f_min e reserve F u v
        (hFloor (u, v, e) (List.mem_cons.mpr (Or.inl rfl))) (by omega)]
      exact drainStream_eq_scheduleStep f_min rest (reserve - e) _
        (fun ev he => Nat.le_trans
          (Nat.le_min.mpr ⟨Nat.le_refl _, hFloor ev (List.mem_cons.mpr (Or.inr he))⟩)
          (guardedShift_floor f_min F u v ev.2.1)) (by omega)

section Drain

variable {ι : Type u} [DecidableEq ι]

theorem guardedShift_above (c : Nat) (f : ι → Nat) (u v : ι) {k : ι} (hv : c < f v)
    (hk : c < f k) : c < guardedShift c f u v k := by
  by_cases huv : u = v
  · rw [huv, guardedShift_self]; exact hk
  by_cases hku : k = u
  · have := two_shiftAmount_le_gap c f u v
    rw [hku] at hk ⊢
    rw [guardedShift_source]; omega
  by_cases hkv : k = v
  · rw [hkv, guardedShift_target c f huv]; omega
  · rw [guardedShift_other c f u v hku hkv]; exact hk

theorem drainStream_sumOver_le {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (events : List (ι × ι × Nat)) (reserve : Nat) (F : ι → Nat),
      Supported L (events.map (fun ev => (ev.1, ev.2.1))) → (∀ ev ∈ events, c ≤ F ev.2.1) →
      sumOver L (drainStream c reserve events F) ≤ sumOver L F
  | [], _, _, _, _ => Nat.le_refl _
  | (u, v, e) :: rest, reserve, F, hS, hF => by
      have ⟨⟨hu, hv⟩, hRest⟩ := supported_cons hS
      have hu : u ∈ L := hu
      have hv : v ∈ L := hv
      exact Nat.le_trans
        (drainStream_sumOver_le hL c rest (reserve - e) (perturbedShift c e reserve F u v) hRest
          (fun ev he => Nat.le_trans
            (Nat.le_min.mpr ⟨Nat.le_refl _, hF ev (List.mem_cons.mpr (Or.inr he))⟩)
            (perturbedShift_floor c e reserve F u v ev.2.1)))
        (sumOver_perturbedShift_le c e reserve F hL hu hv
          (hF (u, v, e) (List.mem_cons.mpr (Or.inl rfl))))

theorem drainStream_sumOver_lt {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (events : List (ι × ι × Nat)) (reserve : Nat) (F : ι → Nat),
      Supported L (events.map (fun ev => (ev.1, ev.2.1))) → (∀ ev ∈ events, c < F ev.2.1) →
      reserve < totalShock events → sumOver L (drainStream c reserve events F) < sumOver L F
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | (u, v, e) :: rest, reserve, F, hS, hF, h => by
      have ⟨⟨hu, hv⟩, hRest⟩ := supported_cons hS
      have hu : u ∈ L := hu
      have hv : v ∈ L := hv
      have hFv : c < F v := hF (u, v, e) (List.mem_cons.mpr (Or.inl rfl))
      have hF' : ∀ ev ∈ rest, c < F ev.2.1 := fun ev he => hF ev (List.mem_cons.mpr (Or.inr he))
      have h' : reserve < e + totalShock rest := h
      show sumOver L (drainStream c (reserve - e) rest (perturbedShift c e reserve F u v)) < _
      rcases Nat.lt_or_ge reserve e with he | he
      · have h1 := drainStream_sumOver_le hL c rest (reserve - e)
          (perturbedShift c e reserve F u v) hRest (fun ev hev => Nat.le_trans
            (Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_of_lt (hF' ev hev)⟩)
            (perturbedShift_floor c e reserve F u v ev.2.1))
        have h2 := sumOver_perturbedShift hL c e reserve F hu hv
        have h3 : c < guardedShift c F u v v := guardedShift_above c F u v hFv hFv
        unfold perturbLoss at h2
        omega
      · rw [perturbedShift_eq_of_le c e reserve F u v (Nat.le_of_lt hFv) he,
          ← sumOver_guardedShift hL c F hu hv]
        exact drainStream_sumOver_lt hL c rest (reserve - e) _ hRest
          (fun ev hev => guardedShift_above c F u v hFv (hF' ev hev)) (by omega)

/-- **And it is needed, if every receiver starts above the floor**: then the stream does what the
    schedule does without shocks exactly when the reserve covers the sum of the shocks. -/
theorem drainStream_eq_scheduleStep_iff (f_min : Nat) (events : List (ι × ι × Nat))
    (reserve : Nat) (F : ι → Nat) (hAbove : ∀ ev ∈ events, f_min < F ev.2.1) :
    drainStream f_min reserve events F =
      scheduleStep f_min (events.map (fun ev => (ev.1, ev.2.1))) F ↔
    totalShock events ≤ reserve := by
  constructor
  · intro h
    obtain ⟨L, hL, hS⟩ := exists_support (events.map (fun ev => (ev.1, ev.2.1)))
    refine Nat.le_of_not_lt fun short => ?_
    have lt := drainStream_sumOver_lt hL f_min events reserve F hS hAbove short
    rw [h, sweep_sumOver hL f_min _ hS F] at lt
    exact Nat.lt_irrefl _ lt
  · exact drainStream_eq_scheduleStep f_min events reserve F
      (fun ev he => Nat.le_of_lt (hAbove ev he))

end Drain

/-- Two agents hold 20 each. Two shocks of 4 against one reserve of 4 cost the receiver 4. -/
example : (drainStream 0 4 [(0, 1, 4), (0, 1, 4)] (fun _ : Nat => 20)) 0 = 20 ∧
    (drainStream 0 4 [(0, 1, 4), (0, 1, 4)] (fun _ : Nat => 20)) 1 = 16 := by decide

/-! ### The population `Fin n` -/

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

/-- The population of all of `Fin n`: every index once. -/
def finPopulation (n : Nat) : Population (Fin n) where
  agents := finList n
  nodup  := finList_nodup n

end CosmicCovenant.Network
