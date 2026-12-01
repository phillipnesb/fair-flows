import CosmicCovenant.Protocol.Network
import CosmicCovenant.Abstract.Schedules
import CosmicCovenant.Abstract.Mean

/-!
# Outcomes of mutual aid (protocol vocabulary)

Corollaries of `Abstract.Schedules`, `Abstract.Profile` and `Abstract.Mean`:

* in any order of mutual-aid steps, at most half the excess energy of them move anything;
* fair route streams reach balance and stay there;
* complete schedules end with every agent holding `⌊S/n⌋` or `⌈S/n⌉`, exactly `S mod n` of
  them the larger, at minimal system energy — independent of schedule order and labelling;
* every agent then holds within one unit of the exact mean.
-/

universe u

namespace CosmicCovenant.Network

open CosmicCovenant.Abstract

variable {ι : Type u} [DecidableEq ι]

/-- **Any order.** Whatever order mutual-aid steps are taken in, at most
    `excessPotential / 2` of them move a positive amount. -/
theorem mutualAid_productive_steps_le (P : Population ι) (f_min : Nat) (s : Nat → ι × ι)
    (hs : RunSupported P.agents s) (F : ι → Nat) (t : Nat) :
    productiveCount f_min s F t ≤ excessPotential P.agents F / 2 :=
  productiveCount_le P.nodup f_min s hs F t

/-- **Fair streams.** If every route of `sched` recurs in every window of `W` steps, the state
    is balanced on `sched` by time `(excessPotential / 2) · W`. -/
theorem mutualAid_fair_reaches_balanced (P : Population ι) (f_min : Nat) (s : Nat → ι × ι)
    (hs : RunSupported P.agents s) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i)
    (sched : List (ι × ι)) (W : Nat) (hfair : ∀ t, ∀ e ∈ sched, ∃ i, i < W ∧ s (t + i) = e) :
    ∃ T, T ≤ excessPotential P.agents F / 2 * W ∧
      ∀ e ∈ sched, run f_min s F T e.1 ≤ run f_min s F T e.2 + 1 :=
  fair_run_reaches_balanced P.nodup f_min s hs F hFloor sched W hfair

/-- **Outcome profile.** On a complete schedule, iterated epochs reach a state where every agent
    holds `S / n` or `S / n + 1` (exactly `S % n` agents the larger) at minimal system energy. -/
theorem iteratedScheduleStep_reaches_profile (P : Population ι) (hne : P.agents ≠ [])
    (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (hC : Complete P.agents sched) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    ∃ k ≤ excessPotential P.agents F / 2,
      (∀ i ∈ P.agents, iteratedScheduleStep f_min sched k F i = totalMass P F / P.agents.length ∨
        iteratedScheduleStep f_min sched k F i = totalMass P F / P.agents.length + 1) ∧
      sumOver P.agents (fun i => iteratedScheduleStep f_min sched k F i -
        totalMass P F / P.agents.length) = totalMass P F % P.agents.length ∧
      ∀ G : ι → Nat, totalMass P G = totalMass P F →
        systemEnergy P (iteratedScheduleStep f_min sched k F) ≤ systemEnergy P G :=
  sweep_reaches_profile P.nodup hne f_min sched hValid hC F hFloor

/-- **Exact mean.** On a complete schedule, iterated epochs reach a state where every agent
    holds within one unit of the mean: `|n · F i − S| < n`. -/
theorem iteratedScheduleStep_reaches_mean (P : Population ι) (hne : P.agents ≠ [])
    (f_min : Nat) (sched : List (ι × ι)) (hValid : ValidSchedule P sched)
    (hC : Complete P.agents sched) (F : ι → Nat) (hFloor : ∀ i, f_min ≤ F i) :
    ∃ k ≤ excessPotential P.agents F / 2, ∀ i ∈ P.agents,
      P.agents.length * iteratedScheduleStep f_min sched k F i <
          totalMass P F + P.agents.length ∧
        totalMass P F < P.agents.length * iteratedScheduleStep f_min sched k F i +
          P.agents.length :=
  sweep_reaches_mean P.nodup hne f_min sched hValid hC F hFloor

end CosmicCovenant.Network
