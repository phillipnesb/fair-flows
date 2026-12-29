import CosmicCovenant.Abstract.Sweep

/-!
# Parallel moves (Part VII)

When no two pairs of a schedule share a holder, the pairs may all move at once. Computing every
amount from the starting state and applying all of them together gives the same state as the sweep
(`sweep_eq_allAtOnce`), in any order of the schedule (`sweep_perm_of_apart`). So the theorems about
sweeps hold for such simultaneous moves too. In a longer schedule, two neighbouring steps that share
no holder may be swapped wherever they stand (`sweep_swap`).
-/

namespace CosmicCovenant.Parallel

open CosmicCovenant CosmicCovenant.Abstract

universe u

variable {ι : Type u}

/-- The amount moved depends only on the two holders involved. -/
theorem shiftAmount_congr (c : Nat) {f g : ι → Nat} {u v : ι} (hu : g u = f u) (hv : g v = f v) :
    shiftAmount c g u v = shiftAmount c f u v := by
  unfold shiftAmount
  rw [hu, hv]

variable [DecidableEq ι]

/-- **Disjoint moves commute**: if the pairs `(u, v)` and `(a, b)` share no holder, the two
    guarded moves give the same state in either order. -/
theorem guardedShift_comm (c : Nat) (f : ι → Nat) {u v a b : ι}
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    guardedShift c (guardedShift c f u v) a b = guardedShift c (guardedShift c f a b) u v := by
  by_cases huv : u = v
  · subst huv
    rw [guardedShift_self, guardedShift_self]
  by_cases hab : a = b
  · subst hab
    rw [guardedShift_self, guardedShift_self]
  have sab : shiftAmount c (guardedShift c f u v) a b = shiftAmount c f a b :=
    shiftAmount_congr c (guardedShift_other c f u v (Ne.symm hua) (Ne.symm hva))
      (guardedShift_other c f u v (Ne.symm hub) (Ne.symm hvb))
  have suv : shiftAmount c (guardedShift c f a b) u v = shiftAmount c f u v :=
    shiftAmount_congr c (guardedShift_other c f a b hua hub) (guardedShift_other c f a b hva hvb)
  funext k
  by_cases hku : k = u
  · subst hku
    rw [guardedShift_other c _ a b hua hub, guardedShift_source, guardedShift_source, suv,
      guardedShift_other c f a b hua hub]
  by_cases hkv : k = v
  · subst hkv
    rw [guardedShift_other c _ a b hva hvb, guardedShift_target c f huv,
      guardedShift_target c _ huv, suv, guardedShift_other c f a b hva hvb]
  by_cases hka : k = a
  · subst hka
    rw [guardedShift_source, sab, guardedShift_other c f u v hku hkv,
      guardedShift_other c _ u v hku hkv, guardedShift_source]
  by_cases hkb : k = b
  · subst hkb
    rw [guardedShift_target c _ hab, sab, guardedShift_other c f u v hku hkv,
      guardedShift_other c _ u v hku hkv, guardedShift_target c f hab]
  · rw [guardedShift_other c _ a b hka hkb, guardedShift_other c f u v hku hkv,
      guardedShift_other c _ u v hku hkv, guardedShift_other c f a b hka hkb]

theorem sweep_append (c : Nat) : ∀ (xs ys : List (ι × ι)) (f : ι → Nat),
    sweep c (xs ++ ys) f = sweep c ys (sweep c xs f)
  | [], _, _ => rfl
  | (u, v) :: xs, ys, f => sweep_append c xs ys (guardedShift c f u v)

/-- **Neighbouring steps that share no holder may be swapped**, anywhere in a schedule. -/
theorem sweep_swap (c : Nat) (pre : List (ι × ι)) {u v a b : ι} (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (rest : List (ι × ι)) (f : ι → Nat) :
    sweep c (pre ++ (u, v) :: (a, b) :: rest) f = sweep c (pre ++ (a, b) :: (u, v) :: rest) f := by
  rw [sweep_append, sweep_append]
  show sweep c rest (guardedShift c (guardedShift c _ u v) a b) =
    sweep c rest (guardedShift c (guardedShift c _ a b) u v)
  rw [guardedShift_comm c _ hua hub hva hvb]

/-- Two pairs share no holder. -/
def Apart (p q : ι × ι) : Prop := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- What `k` gives when every pair acts at once on the state `f`. -/
def gives (c : Nat) (f : ι → Nat) (pairs : List (ι × ι)) (k : ι) : Nat :=
  sumOver pairs (fun e => if e.1 = k then shiftAmount c f e.1 e.2 else 0)

/-- What `k` receives when every pair acts at once on the state `f`. -/
def gets (c : Nat) (f : ι → Nat) (pairs : List (ι × ι)) (k : ι) : Nat :=
  sumOver pairs (fun e => if e.2 = k then shiftAmount c f e.1 e.2 else 0)

/-- All pairs move at the same time, each amount computed from the starting state. Meant for pairs
    that share no holder: a giver in several pairs could hand out more than it has. -/
def allAtOnce (c : Nat) (pairs : List (ι × ι)) (f : ι → Nat) : ι → Nat :=
  fun k => f k - gives c f pairs k + gets c f pairs k

/-- **Moves on disjoint pairs may all happen at once**: if no two pairs of the schedule share a
    holder, moving them all at the same time is the same as the sweep. -/
theorem sweep_eq_allAtOnce (c : Nat) : ∀ (pairs : List (ι × ι)) (f : ι → Nat),
    pairs.Pairwise Apart → sweep c pairs f = allAtOnce c pairs f
  | [], f, _ => by
      funext k
      show f k = f k - sumOver [] _ + sumOver [] _
      rw [sumOver_nil, sumOver_nil, Nat.sub_zero, Nat.add_zero]
  | (u, v) :: rest, f, h => by
      rw [List.pairwise_cons] at h
      obtain ⟨hap, hrest⟩ := h
      show sweep c rest (guardedShift c f u v) = _
      rw [sweep_eq_allAtOnce c rest _ hrest]
      funext k
      -- the later pairs see the same two holdings, so compute the same amounts
      have hamt : ∀ e ∈ rest, shiftAmount c (guardedShift c f u v) e.1 e.2 =
          shiftAmount c f e.1 e.2 := by
        intro e he
        obtain ⟨h1, h2, h3, h4⟩ := hap e he
        exact shiftAmount_congr c (guardedShift_other c f u v (Ne.symm h1) (Ne.symm h3))
          (guardedShift_other c f u v (Ne.symm h2) (Ne.symm h4))
      have hg : gives c (guardedShift c f u v) rest k = gives c f rest k :=
        sumOver_congr rest (fun e he => by rw [hamt e he])
      have hr : gets c (guardedShift c f u v) rest k = gets c f rest k :=
        sumOver_congr rest (fun e he => by rw [hamt e he])
      show guardedShift c f u v k - gives c (guardedShift c f u v) rest k +
          gets c (guardedShift c f u v) rest k =
        f k - gives c f ((u, v) :: rest) k + gets c f ((u, v) :: rest) k
      rw [hg, hr]
      have e1 : gives c f ((u, v) :: rest) k =
          (if u = k then shiftAmount c f u v else 0) + gives c f rest k := sumOver_cons _ _ _
      have e2 : gets c f ((u, v) :: rest) k =
          (if v = k then shiftAmount c f u v else 0) + gets c f rest k := sumOver_cons _ _ _
      rw [e1, e2]
      have none_gives : (k = u ∨ k = v) → gives c f rest k = 0 := by
        intro hk
        have hz : ∀ e ∈ rest, (if e.1 = k then shiftAmount c f e.1 e.2 else 0) = 0 := by
          intro e he
          obtain ⟨h1, h2, h3, h4⟩ := hap e he
          exact if_neg' (fun h => hk.elim (fun h' => h1 (h'.symm.trans h.symm))
            (fun h' => h3 (h'.symm.trans h.symm)))
        unfold gives
        rw [sumOver_congr rest (g := fun _ => 0) hz, sumOver_zero]
      have none_gets : (k = u ∨ k = v) → gets c f rest k = 0 := by
        intro hk
        have hz : ∀ e ∈ rest, (if e.2 = k then shiftAmount c f e.1 e.2 else 0) = 0 := by
          intro e he
          obtain ⟨h1, h2, h3, h4⟩ := hap e he
          exact if_neg' (fun h => hk.elim (fun h' => h2 (h'.symm.trans h.symm))
            (fun h' => h4 (h'.symm.trans h.symm)))
        unfold gets
        rw [sumOver_congr rest (g := fun _ => 0) hz, sumOver_zero]
      by_cases huv : u = v
      · subst huv
        rw [guardedShift_self, shiftAmount_self]
        have z : ∀ p : Prop, [Decidable p] → (if p then 0 else 0) = 0 := by
          intro p _; split <;> rfl
        rw [z, Nat.zero_add, Nat.zero_add]
      by_cases hku : k = u
      · rw [none_gives (Or.inl hku), none_gets (Or.inl hku), if_pos' hku.symm,
          if_neg' (fun h : v = k => huv (hku.symm.trans h.symm)), hku, guardedShift_source]
        omega
      by_cases hkv : k = v
      · rw [none_gives (Or.inr hkv), none_gets (Or.inr hkv), if_pos' hkv.symm,
          if_neg' (fun h : u = k => hku h.symm), hkv, guardedShift_target c f huv]
        omega
      · rw [if_neg' (fun h : u = k => hku h.symm), if_neg' (fun h : v = k => hkv h.symm),
          guardedShift_other c f u v hku hkv]
        omega

/-- **Any order**: when no two pairs share a holder, every order of the schedule gives the same
    state. -/
theorem sweep_perm_of_apart (c : Nat) {pairs pairs' : List (ι × ι)} (hp : pairs.Perm pairs')
    (h : pairs.Pairwise Apart) (f : ι → Nat) : sweep c pairs f = sweep c pairs' f := by
  have h' : pairs'.Pairwise Apart := hp.pairwise h
    (fun ⟨h1, h2, h3, h4⟩ => ⟨Ne.symm h1, Ne.symm h3, Ne.symm h2, Ne.symm h4⟩)
  rw [sweep_eq_allAtOnce c pairs f h, sweep_eq_allAtOnce c pairs' f h']
  funext k
  show f k - sumOver pairs _ + sumOver pairs _ = f k - sumOver pairs' _ + sumOver pairs' _
  rw [sumOver_perm hp, sumOver_perm hp]

/-- Example: on `(40, 12, 20, 2)` the moves `0 → 1` and `2 → 3` give `(26, 26, 11, 11)` in
    either order. -/
theorem ex_parallel :
    [0, 1, 2, 3].map (sweep 0 [((0 : Nat), 1), (2, 3)]
      (fun i => if i = 0 then 40 else if i = 1 then 12 else if i = 2 then 20 else 2)) =
        [26, 26, 11, 11] ∧
    [0, 1, 2, 3].map (sweep 0 [((2 : Nat), 3), (0, 1)]
      (fun i => if i = 0 then 40 else if i = 1 then 12 else if i = 2 then 20 else 2)) =
        [26, 26, 11, 11] := by decide

end CosmicCovenant.Parallel
