/-!
# Timetable: what a relay can promise, with and without the meetings known ahead (Part V)

A message moves only when two devices meet. A timetable is a log of meetings, newest first;
`(u, v)` means that `u` can hand something to `v` at that moment, so a two-way meeting is two
entries. A `Rule` says who holds a copy after each log: it sees all the meetings so far and none
still to come. To know the timetable is then a matter of the order of quantifiers: with it a rule
may be chosen for the log, without it one rule must serve every log.

* **With the timetable one copy is enough.** Some rule with a single copy ends at `b` exactly when
  a chain of meetings in time order leads from `a` to `b` (`one_copy_iff`).
* **Without it a limit on copies is a blind spot.** After any log that does not
  lead to `d`, but on which more devices could hold a copy than do, one more meeting is a miss
  (`one_more_meeting_misses`). Among `L + 2` devices or more, `L + 1` meetings are enough, whoever
  sends and whoever else is to be reached (`limited_copies_miss`).
* **A smaller group is safe.** Among `L + 1` devices or fewer, for `L ≥ 1`, some rule with `L`
  copies misses nobody (`small_group_misses_nobody`).
* **Dice give a chance, not a promise.** When `a` meets `k` devices in turn and then one of these
  `k + 1` meets `d`, the best chance is `L` in `k + 1`, for `L ≤ k + 1` (`dice_chance_iff`). Dice are
  a mixture of rules fixed before the first meeting, and the meetings do not depend on the throw.
* **Copying at every meeting misses nobody**, and a rule that never misses `d` has to do the same
  for as long as `d` cannot be reached (`flood_misses_nobody`, `sure_rule_floods`).

A rule here knows every meeting so far, anybody's. So the limits hold all the more for devices that
know less, while the rule for a small group may be out of their reach.

**Credits.** For one copy see Ramanathan, Basu and Krishnan (CHANTS 2007, Lemmas 3.5 to 3.7), who
assume unlimited storage. The method for a limit on copies, to see who holds one and then let
somebody else meet the addressee, is in Theorem 1(a) of Balasubramanian, Levine and Venkataramani
(IEEE/ACM Trans. Networking 18, 596, 2010), for rules without dice. The step from one rule to
dice is the usual averaging argument, the easy half of Yao's principle (1977; we have not read
the paper itself). Copying at every meeting is epidemic routing (Vahdat and Becker 2000).
-/

namespace CosmicCovenant.Timetable

universe u

/-- A log of meetings, newest first. `(u, v)`: at that moment `u` can hand something to `v`. -/
abbrev Meetings (ι : Type u) := List (ι × ι)

/-- A chain of meetings, in time order, that leads from `a` to `b`. -/
inductive Journey {ι : Type u} (a : ι) : Meetings ι → ι → Prop
  | start : Journey a [] a
  | wait {s : Meetings ι} {b : ι} (m : ι × ι) : Journey a s b → Journey a (m :: s) b
  | hop {s : Meetings ι} {u : ι} (v : ι) : Journey a s u → Journey a ((u, v) :: s) v

/-- A rule for passing on a message that starts at `a`: who holds a copy after each log. A new
    holder has just met an old one. Copies may be dropped; every entry of the list is a copy. -/
structure Rule {ι : Type u} (a : ι) where
  holders : Meetings ι → List ι
  start : ∀ w, w ∈ holders [] → w = a
  meet : ∀ u v s w, w ∈ holders ((u, v) :: s) → w ∈ holders s ∨ (w = v ∧ u ∈ holders s)

/-- Does `d` hold a copy at any moment of the log? -/
def Rule.reaches {ι : Type u} [DecidableEq ι] {a : ι} (R : Rule a) (d : ι) : Meetings ι → Bool
  | [] => d ∈ R.holders []
  | m :: s => d ∈ R.holders (m :: s) || R.reaches d s

section

variable {ι : Type u} {a b d u v : ι} {s : Meetings ι}

/-! ## A copy can only be where a chain of meetings leads -/

theorem journey_nil : Journey a [] b ↔ b = a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .start⟩

theorem journey_cons : Journey a ((u, v) :: s) b ↔ Journey a s b ∨ (b = v ∧ Journey a s u) :=
  ⟨fun h => by
    cases h with
    | wait _ h => exact .inl h
    | hop _ h => exact .inr ⟨rfl, h⟩,
  fun h => h.elim (.wait _) fun h => h.1 ▸ .hop v h.2⟩

theorem Rule.journey_of_holds (R : Rule a) :
    ∀ {s : Meetings ι} {b : ι}, b ∈ R.holders s → Journey a s b
  | [], b, h => journey_nil.2 (R.start b h)
  | (u, v) :: s, b, h =>
      journey_cons.2 ((R.meet u v s b h).imp R.journey_of_holds (And.imp_right R.journey_of_holds))

-- After `a` has met each device of a list in turn, that list and `a` are what can be reached.
theorem journey_star : ∀ {met : List ι} {u : ι}, Journey a (met.map (a, ·)) u ↔ u ∈ a :: met
  | [], u => by rw [List.map_nil, journey_nil, List.mem_singleton]
  | x :: met, u => by
    rw [List.map_cons, journey_cons, journey_star, journey_star]
    simp only [List.mem_cons, true_or, and_true]
    exact or_right_comm.trans or_assoc

variable [DecidableEq ι]

theorem Rule.reaches_cons (R : Rule a) {m : ι × ι} :
    R.reaches d (m :: s) ↔ d ∈ R.holders (m :: s) ∨ R.reaches d s := by
  simp [Rule.reaches]

theorem Rule.reaches_of_holds (R : Rule a) : ∀ {s : Meetings ι}, d ∈ R.holders s → R.reaches d s
  | [], h => decide_eq_true h
  | _ :: _, h => R.reaches_cons.2 (.inl h)

theorem Rule.journey_of_reaches (R : Rule a) : ∀ {s : Meetings ι}, R.reaches d s → Journey a s d
  | [], h => R.journey_of_holds (of_decide_eq_true h)
  | m :: _, h =>
      (R.reaches_cons.1 h).elim R.journey_of_holds fun h => .wait m (R.journey_of_reaches h)

/-- **Only a holder can deliver**: if `d` could not be reached before, then the meeting `(u, d)`
    brings it a copy only if `u` holds one. -/
theorem Rule.holds_of_reaches (R : Rule a) (no : ¬Journey a s d)
    (h : R.reaches d ((u, d) :: s)) : u ∈ R.holders s :=
  match R.reaches_cons.1 h with
  | .inl h => (R.meet u d s d h).elim (fun h => absurd (R.journey_of_holds h) no) (·.2)
  | .inr h => absurd (R.journey_of_reaches h) no

/-! ## With the timetable: one copy -/

/-- One copy: at the moments that `plan` names its holder hands it over, if it is the giver. -/
def carry (a : ι) (plan : Meetings ι → Bool) : Meetings ι → ι
  | [] => a
  | (u, v) :: s => if plan ((u, v) :: s) ∧ carry a plan s = u then v else carry a plan s

/-- The rule with one copy for each plan of a list. -/
def follow (a : ι) (plans : List (Meetings ι → Bool)) : Rule a where
  holders s := plans.map (carry a · s)
  start _ h := have ⟨_, _, e⟩ := List.mem_map.1 h; e.symm
  meet u v s w h := by
    have ⟨p, hp, e⟩ := List.mem_map.1 h
    simp only [carry] at e
    split at e
    · next c => exact .inr ⟨e.symm, List.mem_map.2 ⟨p, hp, c.2⟩⟩
    · exact .inl (List.mem_map.2 ⟨p, hp, e⟩)

-- The plan of a journey: hand the copy over at each hop. What it says of longer logs is free.
theorem exists_plan (way : Journey a s b) : ∃ p : Meetings ι → Bool,
    ∀ q, (∀ t, t.length ≤ s.length → q t = p t) → carry a q s = b := by
  induction way with
  | start => exact ⟨fun _ => false, fun _ _ => rfl⟩
  | @wait s b m _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨fun t => decide (t.length ≤ s.length) && p t, fun q hq => ?_⟩
    have e := h q fun t ht => by simp [hq t (Nat.le_succ_of_le ht), ht]
    simp [carry, hq (m :: s) (Nat.le_refl _), e, Nat.not_succ_le_self]
  | @hop s u v _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨fun t => decide (s.length < t.length) || p t, fun q hq => ?_⟩
    have e := h q fun t ht => by simp [hq t (Nat.le_succ_of_le ht), Nat.not_lt.2 ht]
    simp [carry, hq ((u, v) :: s) (Nat.le_refl _), e]

/-- **With the timetable one copy is enough**: some rule with a single copy ends at `b` exactly
    when a chain of meetings in time order leads from `a` to `b`. -/
theorem one_copy_iff (a b : ι) (s : Meetings ι) :
    (∃ R : Rule a, (∀ t, (R.holders t).length ≤ 1) ∧ b ∈ R.holders s) ↔ Journey a s b :=
  ⟨fun ⟨R, _, h⟩ => R.journey_of_holds h, fun way =>
    have ⟨p, h⟩ := exists_plan way
    ⟨follow a [p], fun _ => Nat.le_refl 1, List.mem_singleton.2 (h p fun _ _ => rfl).symm⟩⟩

/-! ## Without it: a limit on copies -/

/-- **Pigeonhole principle**: if each member of a duplicate-free list `l` occurs at least `m` times
    in `H`, then `m · |l| ≤ |H|`. -/
theorem mul_length_le_of_count {m : Nat} : ∀ {l H : List ι}, l.Nodup →
    (∀ u ∈ l, m ≤ H.count u) → m * l.length ≤ H.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, H, hl, all => by
    have ⟨hx, hl⟩ := List.nodup_cons.1 hl
    have rest := mul_length_le_of_count (H := H.filter fun z => ¬(z == x)) hl fun u hu => by
      rw [List.count_filter (by simp; exact fun e => hx (e ▸ hu))]
      exact all u (.tail _ hu)
    have first := all x (.head _)
    have : H.length = H.count x + _ :=
      List.length_eq_countP_add_countP (p := (· == x)) (l := H)
    rw [← List.countP_eq_length_filter] at rest
    rw [List.length_cons, Nat.mul_succ]
    omega

theorem exists_not_mem_of_length_lt {l H : List ι} (hl : l.Nodup) (h : H.length < l.length) :
    ∃ u ∈ l, ¬u ∈ H :=
  Decidable.byContradiction fun no => by
    have := mul_length_le_of_count (m := 1) (H := H) hl fun u hu =>
      List.count_pos_iff.2 (Decidable.byContradiction fun c => no ⟨u, hu, c⟩)
    omega

/-- **One more meeting is a miss**: after any log that does not lead to `d`, but on which more
    devices could hold a copy than do, some meeting `(u, d)` makes a way through to `d`, and `d`
    never holds a copy. -/
theorem one_more_meeting_misses (R : Rule a) (no : ¬Journey a s d) {l : List ι} (hl : l.Nodup)
    (could : ∀ u ∈ l, Journey a s u) (more : (R.holders s).length < l.length) :
    ∃ u ∈ l, Journey a ((u, d) :: s) d ∧ ¬R.reaches d ((u, d) :: s) :=
  have ⟨u, hu, out⟩ := exists_not_mem_of_length_lt hl more
  ⟨u, hu, .hop d (could u hu), fun h => out (R.holds_of_reaches no h)⟩

end

theorem exists_all {n : Nat} : ∀ m, m ≤ n →
    ∃ l : List (Fin n), l.length = m ∧ l.Nodup ∧ ∀ x : Fin n, x ∈ l ↔ x.1 < m
  | 0, _ => ⟨[], rfl, .nil, fun _ => ⟨nofun, fun h => absurd h (Nat.not_lt_zero _)⟩⟩
  | m + 1, h => by
    have ⟨l, size, hl, all⟩ := exists_all m (Nat.le_of_succ_le h)
    refine ⟨⟨m, h⟩ :: l, by rw [List.length_cons, size],
      List.nodup_cons.2 ⟨fun c => Nat.lt_irrefl m ((all _).1 c), hl⟩, fun x => ?_⟩
    simp only [List.mem_cons, all, Fin.ext_iff]
    constructor <;> intro h <;> omega

section

variable {ι : Type u} [DecidableEq ι] {a d : ι}

theorem exists_others {l : List ι} (hl : l.Nodup) (had : a ≠ d) : ∀ L, L + 2 ≤ l.length →
    ∃ met : List ι, met.length = L ∧ (d :: a :: met).Nodup
  | 0, _ => ⟨[], rfl, by simp [had.symm]⟩
  | L + 1, h => by
    have ⟨met, size, hm⟩ := exists_others hl had L (Nat.le_of_succ_le h)
    have ⟨x, _, new⟩ := exists_not_mem_of_length_lt (H := d :: a :: met) hl
      (by simp only [List.length_cons]; omega)
    refine ⟨x :: met, by rw [List.length_cons, size], ?_⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hm new ⊢
    exact ⟨⟨hm.1.1, Ne.symm new.1, hm.1.2⟩, ⟨Ne.symm new.2.1, hm.2.1⟩, new.2.2, hm.2.2⟩

/-- **Limited copies cannot promise**: if there are `L + 2` devices or more (`l` names that many),
    then whoever sends and whoever else is to be reached, a rule that never has more than `L` copies
    has a log of `L + 1` meetings with a way through to `d` on which `d` never holds a copy. -/
theorem limited_copies_miss {L : Nat} {l : List ι} (hl : l.Nodup) (hn : L + 2 ≤ l.length)
    (had : a ≠ d) (R : Rule a) (hR : ∀ s, (R.holders s).length ≤ L) :
    ∃ s, s.length = L + 1 ∧ Journey a s d ∧ ¬R.reaches d s := by
  have ⟨met, size, hm⟩ := exists_others hl had L hn
  have ⟨out, hm⟩ := List.nodup_cons.1 hm
  have ⟨u, _, way, missed⟩ := one_more_meeting_misses R (mt journey_star.1 out) hm
    (fun _ => journey_star.2)
    (by rw [List.length_cons, size]; exact Nat.lt_succ_of_le (hR _))
  exact ⟨_, by simp [size], way, missed⟩

end

-- The same for the devices `0, …, n - 1`.
example {n L : Nat} (hn : L + 2 ≤ n) {a d : Fin n} (had : a ≠ d) (R : Rule a)
    (hR : ∀ s, (R.holders s).length ≤ L) :
    ∃ s, s.length = L + 1 ∧ Journey a s d ∧ ¬R.reaches d s :=
  have ⟨_, size, hl, _⟩ := exists_all n (Nat.le_refl n)
  limited_copies_miss hl (size.symm ▸ hn) had R hR

section

variable {ι : Type u} [DecidableEq ι] {a d u : ι} {s : Meetings ι}

/-! ## Copying at every meeting -/

/-- The holders if a copy is made at every meeting, newest first. -/
def flood (a : ι) : Meetings ι → List ι
  | [] => [a]
  | (u, v) :: s => let h := flood a s; if u ∈ h ∧ ¬v ∈ h then v :: h else h

theorem mem_flood : ∀ {s : Meetings ι} {w : ι}, w ∈ flood a s ↔ Journey a s w
  | [], w => by rw [journey_nil]; exact List.mem_singleton
  | (u, v) :: s, w => by
    rw [journey_cons, ← mem_flood, ← mem_flood]
    simp only [flood]
    split
    · next c => simp [c.1, or_comm]
    · next c =>
      exact ⟨.inl, fun h => h.elim id fun h =>
        Decidable.byContradiction fun n => c ⟨h.2, h.1 ▸ n⟩⟩

theorem flood_nodup : ∀ s : Meetings ι, (flood a s).Nodup
  | [] => by simp [flood]
  | (u, v) :: s => by
    simp only [flood]
    split
    · next c => exact List.nodup_cons.2 ⟨c.2, flood_nodup s⟩
    · exact flood_nodup s

/-- **Copying at every meeting misses nobody**: some rule has a copy with exactly the devices that
    can be reached, after every log. -/
theorem flood_misses_nobody (a : ι) :
    ∃ R : Rule a, ∀ s u, u ∈ R.holders s ↔ Journey a s u := by
  refine ⟨⟨flood a, fun _ => List.mem_singleton.1, fun u v s w h => ?_⟩, fun _ _ => mem_flood⟩
  simpa only [mem_flood, journey_cons] using h

/-- **It is the only sure way**: a rule that never misses `d` has a copy with exactly the devices
    that can be reached, for as long as `d` is not one of them. -/
theorem sure_rule_floods (R : Rule a) (never : ∀ s, Journey a s d → R.reaches d s)
    (no : ¬Journey a s d) : u ∈ R.holders s ↔ Journey a s u :=
  ⟨R.journey_of_holds, fun way => R.holds_of_reaches no (never _ (.hop d way))⟩

/-! ## A small group -/

/-- Copy at every meeting, but keep only the newest `L` copies. Among `L + 1` devices this is a
    rule: no copy has to go before the last of them gets one. -/
def keepNewest (a : ι) {L : Nat} (few : ∀ l : List ι, l.Nodup → l.length ≤ L + 1) : Rule a where
  holders s := (flood a s).take L
  start _ h := List.mem_singleton.1 (List.mem_of_mem_take h)
  meet u v s w h := by
    simp only [flood] at h
    split at h
    · next c =>
      have room := Nat.le_of_succ_le_succ (few _ (List.nodup_cons.2 ⟨c.2, flood_nodup s⟩))
      show w ∈ (flood a s).take L ∨ w = v ∧ u ∈ (flood a s).take L
      rw [List.take_of_length_le room]
      exact (List.mem_cons.1 (List.mem_of_mem_take h)).elim (fun e => .inr ⟨e, c.1⟩) .inl
    · exact .inl h

theorem keepNewest_reaches {L : Nat} (few : ∀ l : List ι, l.Nodup → l.length ≤ L + 2) :
    ∀ {s : Meetings ι}, Journey a s d → (keepNewest a few).reaches d s
  | [], h => decide_eq_true (journey_nil.1 h ▸ .head _ : d ∈ [a].take (L + 1))
  | (u, v) :: s, h => (Rule.reaches_cons _).2 <| by
    by_cases old : d ∈ flood a s
    · exact .inr (keepNewest_reaches few (mem_flood.1 old))
    · have ⟨e, hu⟩ := (journey_cons.1 h).resolve_left (mt mem_flood.2 old)
      have : flood a ((u, v) :: s) = d :: flood a s := by
        simp [flood, mem_flood.2 hu, ← e, old]
      exact .inl (show d ∈ (flood a ((u, v) :: s)).take (L + 1) from this ▸ .head _)

/-- **A smaller group is safe**: among `L + 1` devices or fewer, for `L ≥ 1`, some rule that
    never has more than `L` copies reaches everything that can be reached, on every log. -/
theorem small_group_misses_nobody {n L : Nat} (hn : n ≤ L + 1) (hL : 1 ≤ L) (a : Fin n) :
    ∃ R : Rule a, (∀ s, (R.holders s).length ≤ L) ∧ ∀ s d, Journey a s d → R.reaches d s :=
  have few (l : List (Fin n)) (h : l.Nodup) : l.length ≤ L + 1 := Nat.le_of_not_lt fun more =>
    have ⟨_, size, _, all⟩ := exists_all n (Nat.le_refl n)
    have ⟨x, _, out⟩ :=
      exists_not_mem_of_length_lt h (size.symm ▸ Nat.lt_of_le_of_lt hn more)
    out ((all x).2 x.2)
  match L, hL with
  | _ + 1, _ =>
      ⟨keepNewest a few, fun _ => List.length_take_le .., fun _ _ => keepNewest_reaches few⟩

/-! ## Dice

A rule that throws dice is a list of rules, one for each way they can fall, all equally likely. -/

/-- The plan for a copy meant for `u`: it goes to `u` or to `d` and to nobody else. -/
def meantFor (d u : ι) : Meetings ι → Bool
  | [] => false
  | (_, v) :: _ => u = v ∨ d = v

theorem carry_star : ∀ {met : List ι}, (d :: a :: met).Nodup →
    carry a (meantFor d u) (met.map (a, ·)) = if u ∈ met then u else a
  | [], _ => by simp [carry]
  | x :: met, h => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    have ih : carry a (meantFor d u) (met.map (a, ·)) = _ := carry_star (by simp [h])
    simp only [List.map_cons, carry, meantFor, decide_eq_true_eq, ih, List.mem_cons]
    by_cases hu : u ∈ met <;> by_cases e : u = x <;> simp_all

/-- Copies dealt round the list `l` like cards, `L` for each fall: who gets one in fall `j`. -/
def hand (l : List ι) (L j : Nat) : List ι :=
  (List.range L).filterMap fun i => l[(L * j + i) % l.length]?

-- Dealing round is fair: with `L ≤ |l|` and `m · |l| ≤ L · N` each member of `l` is served in at
-- least `m` of the first `N` falls.
theorem hand_fair {l : List ι} {L m N : Nat} (hu : u ∈ l) (hL : L ≤ l.length)
    (enough : m * l.length ≤ L * N) : m ≤ (List.range N).countP fun j => u ∈ hand l L j := by
  have ⟨t, ht, here⟩ := List.getElem_of_mem hu
  have turn : ∀ N, L * N ≤ t + l.length * (List.range N).countP fun j => u ∈ hand l L j := by
    intro N
    induction N with
    | zero => exact Nat.zero_le _
    | succ N ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, Nat.mul_succ]
      generalize (List.range N).countP _ = c at ih ⊢
      split
      · rw [Nat.mul_succ]
        omega
      · next h =>
        refine Nat.le_of_not_lt fun lt => h (decide_eq_true (List.mem_filterMap.2
          ⟨t + l.length * c - L * N, List.mem_range.2 ?_, ?_⟩))
        · rw [Nat.add_zero] at lt
          omega
        · rw [Nat.add_sub_cancel' ih, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
            List.getElem?_eq_getElem ht, here]
  refine Nat.le_of_not_lt fun lt => ?_
  have := Nat.mul_le_mul_left l.length lt
  have := turn N
  rw [Nat.mul_succ, Nat.mul_comm _ m] at *
  omega

-- All the copies of all the falls in one list `H`: it names `u` at least as often as the meeting
-- `(u, d)` delivers.
theorem exists_heap (no : ¬Journey a s d) {L : Nat} : ∀ dice : List (Rule a),
    (∀ R ∈ dice, (R.holders s).length ≤ L) → ∃ H : List ι, H.length ≤ L * dice.length ∧
      ∀ u, dice.countP (·.reaches d ((u, d) :: s)) ≤ H.count u
  | [], _ => ⟨[], Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | R :: dice, hR => by
    have ⟨H, size, count⟩ := exists_heap no dice fun R h => hR R (.tail _ h)
    refine ⟨R.holders s ++ H, ?_, fun u => ?_⟩
    · have := hR R (.head _)
      rw [List.length_append, List.length_cons, Nat.mul_succ]
      omega
    · have := count u
      rw [List.countP_cons, List.count_append]
      split
      · next h =>
        have := List.count_pos_iff.2 (R.holds_of_reaches no h)
        omega
      · omega

/-- **With dice the best chance is `L` in `k + 1`**, for `L ≤ k + 1`: when `a` meets the `k` devices
    of `met` in turn and then one of these `k + 1` meets `d`, where `d`, `a` and the `k` are all
    different, some dice with `N` falls and at most `L` copies reach `d` in at least `m` of them,
    whichever it is, exactly when `m · (k + 1) ≤ L · N`. -/
theorem dice_chance_iff (met : List ι) (hm : (d :: a :: met).Nodup) {L : Nat}
    (hL : L ≤ met.length + 1) (m N : Nat) :
    (∃ dice : List (Rule a), dice.length = N ∧ (∀ R ∈ dice, ∀ s, (R.holders s).length ≤ L) ∧
      ∀ u ∈ a :: met, m ≤ dice.countP (·.reaches d ((u, d) :: met.map (a, ·)))) ↔
    m * (met.length + 1) ≤ L * N := by
  constructor
  · intro ⟨dice, size, hR, all⟩
    have ⟨out, hm⟩ := List.nodup_cons.1 hm
    have ⟨H, total, count⟩ :=
      exists_heap (mt journey_star.1 out) dice fun R h => hR R h (met.map (a, ·))
    exact size ▸ Nat.le_trans
      (mul_length_le_of_count hm fun u hu => Nat.le_trans (all u hu) (count u)) total
  · intro enough
    refine ⟨(List.range N).map fun j => follow a ((hand (a :: met) L j).map (meantFor d)),
      by simp, fun R h s => ?_, fun u hu => ?_⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
      simpa [follow, hand] using List.length_filterMap_le
        (fun i => (a :: met)[(L * j + i) % (a :: met).length]?) (List.range L)
    · have carried : carry a (meantFor d u) (met.map (a, ·)) = u := by
        rw [carry_star hm]
        split
        · rfl
        · next c => exact ((List.mem_cons.1 hu).resolve_right c).symm
      rw [List.countP_map]
      refine Nat.le_trans (hand_fair hu hL enough)
        (List.countP_mono_left fun j _ hj => Rule.reaches_of_holds _ ?_)
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨u, of_decide_eq_true hj, rfl⟩, by
        simp [carry, meantFor, carried]⟩

end

/-- Example: `0` meets `1`, then `1` meets `2`, and the message gets through; in the other order it
    does not reach `2`. -/
theorem ex_order_matters :
    flood 0 [((1 : Nat), 2), (0, 1)] = [2, 1, 0] ∧ flood 0 [((0 : Nat), 1), (1, 2)] = [1, 0] := by
  decide

end CosmicCovenant.Timetable
