import CosmicCovenant.Protocol.Network
import CosmicCovenant.Abstract.Schedules
import CosmicCovenant.Abstract.Mean

/-!
# Where mutual aid ends

Corollaries of `Abstract.Schedules`, `Abstract.Profile` and `Abstract.Mean` in the words of
`Protocol.Network`. Here `n` is the number of agents, `S` their total and `E = excessPotential` the
excess energy at the start.

* **Any order.** Whatever order the steps are taken in, at most `E / 2` of them move anything.
* **Every route again and again.** If every agent starts at or above the floor and every scheduled
  route comes up in every `W` successive steps, the state is balanced on these routes at some time up
  to `(E / 2)·W`. If no other routes are used, nothing moves after that time; other routes could
  break the balance again.
* **Everyone meets everyone.** If every ordered pair of agents is scheduled and `n · f_min ≤ S`, then
  from pass `E / 2` on every agent holds `⌊S/n⌋` or one more, exactly `S mod n` of them one more, and
  no way to share the same total has a smaller sum of squares. Who holds the extra units depends on
  the order of the schedule; how many do does not. Each agent is within one unit of the mean `S/n`.

Such an end state is the quantized consensus distribution of Kashyap, Başar and Srikant (2007,
equation (1)).
-/

universe u

namespace CosmicCovenant.Network

open CosmicCovenant.Abstract

variable {ι : Type u} [DecidableEq ι]

/-- **Any order.** Whatever order mutual-aid steps are taken in, at most `E / 2` of them move
    anything. No floor is assumed. -/
theorem mutualAid_productive_steps_le (P : Population ι) (f_min : Nat) (s : Nat → ι × ι)
    (hs : RunSupported P.agents s) (F : ι → Nat) (t : Nat) :
    productiveCount f_min s F t ≤ excessPotential P.agents F / 2 :=
  productiveCount_le P.nodup f_min s hs F t

/-- **Every route again and again.** Suppose every agent starts at or above the floor and every route
    of `sched` comes up in every `W` successive steps. Then at some time `T ≤ (E / 2)·W` every giver
    in `sched` holds at most one unit more than its receiver. If the steps use only routes of `sched`,
    nothing moves after `T`. -/
theorem mutualAid_fair_reaches_balanced (P : Population ι) (f_min : Nat) (s : Nat → ι × ι)
    (hs : RunSupported P.agents s) (F : ι → Nat) (hFloor : ∀ i ∈ P.agents, f_min ≤ F i)
    (sched : List (ι × ι)) (W : Nat) (hfair : ∀ t, ∀ e ∈ sched, ∃ i, i < W ∧ s (t + i) = e) :
    ∃ T, T ≤ excessPotential P.agents F / 2 * W ∧
      (∀ e ∈ sched, run f_min s F T e.1 ≤ run f_min s F T e.2 + 1) ∧
      ((∀ t, s t ∈ sched) → ∀ t, T ≤ t → run f_min s F t = run f_min s F T) := by
  obtain ⟨T, hT, hb, hstay⟩ := windowed_run_settles P.nodup f_min s hs F sched W hfair
  refine ⟨T, hT, fun e he => ?_, hstay⟩
  obtain ⟨i, _, hi⟩ := hfair 0 e he
  have hv : e.2 ∈ P.agents := hi ▸ (hs (0 + i)).2
  have h1 := run_floor f_min s F e.2 T
  have h2 := hFloor e.2 hv
  rcases hb e he with h | h
  · omega
  · exact h

/-- **Outcome profile.** If every ordered pair of agents is scheduled and the total is at least
    `n · f_min`, then from pass `E / 2` on every agent holds `S / n` or `S / n + 1`, exactly `S % n`
    agents hold `S / n + 1`, and no state with the same total has a smaller sum of squares. -/
theorem iteratedScheduleStep_reaches_profile (P : Population ι)
    (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (hC : Complete P.agents sched) (F : ι → Nat)
    (hTotal : P.agents.length * f_min ≤ totalMass P F) {k : Nat}
    (hk : excessPotential P.agents F / 2 ≤ k) :
    (∀ i ∈ P.agents, iteratedScheduleStep f_min sched k F i = totalMass P F / P.agents.length ∨
      iteratedScheduleStep f_min sched k F i = totalMass P F / P.agents.length + 1) ∧
    countVal P.agents (iteratedScheduleStep f_min sched k F)
      (totalMass P F / P.agents.length + 1) = totalMass P F % P.agents.length ∧
    ∀ G : ι → Nat, totalMass P G = totalMass P F →
      systemEnergy P (iteratedScheduleStep f_min sched k F) ≤ systemEnergy P G := by
  have hprof := sweep_reaches_profile P.nodup f_min sched hValid hC F hTotal hk
  have hclose := sweep_reaches_close P.nodup f_min sched hValid hC F hTotal hk
  have hsum := iter_sweep_sumOver P.nodup f_min sched hValid k F
  exact ⟨hprof.1, hprof.2, fun G hG =>
    (sqSumOver_minimal_iff P.nodup _).2 hclose G (hG.trans hsum.symm)⟩

/-- **Within one unit of the mean.** Under the same hypotheses, `|n · F i − S| < n` for every agent
    from pass `E / 2` on. -/
theorem iteratedScheduleStep_within_one_of_mean (P : Population ι)
    (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (hC : Complete P.agents sched) (F : ι → Nat)
    (hTotal : P.agents.length * f_min ≤ totalMass P F) {k : Nat}
    (hk : excessPotential P.agents F / 2 ≤ k) :
    ∀ i ∈ P.agents,
      P.agents.length * iteratedScheduleStep f_min sched k F i <
          totalMass P F + P.agents.length ∧
        totalMass P F < P.agents.length * iteratedScheduleStep f_min sched k F i +
          P.agents.length :=
  sweep_within_one_of_mean P.nodup f_min sched hValid hC F hTotal hk

end CosmicCovenant.Network
