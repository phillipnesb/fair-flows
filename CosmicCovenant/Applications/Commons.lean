import CosmicCovenant.Abstract.Sweep

/-!
# Commons (Part VIII): lossy transfers and protected accounts

* **Lossy transfers.** A power line or a pipe may deliver less than was sent. `lossyShift` sends
  the guarded amount `t` and delivers some `d ≤ t`; the rest is gone. What is held afterwards and
  what was lost add up to what was held before (`lossy_ledger`), and an account at or above the
  floor stays there (`lossy_floor`, `lossyRun_floor`).
* **Lossy sharing settles.** All that is ever sent, in any order and with any losses, is at most the
  number of accounts times what they hold above the floor at the start (`lossySent_le_above`). So
  however many rounds there are, at most that many of them send anything (`busyRounds_le_above`). A
  round that sends nothing need not be the last, unless every round uses the same lines: then
  nothing is sent after it (`lossy_rounds_settle`, `lossy_rest_is_for_good`). Much of the total may
  be lost by then (`ex_lossy_settles`).
* **Protected accounts.** A sweep never lowers an account that it does not schedule as a giver
  (`protected_never_decreases`). A shock (Part II) or the levy of Part IX is not a sweep and can
  lower it.

**Credits.** `lossy_pair_descent` extends to transfers with loss the drop of `2 t²` in Lemma 1 of
Dinitz, Dolev and Kumar (2020, arXiv:2010.02486).
-/

namespace CosmicCovenant.Commons

open CosmicCovenant CosmicCovenant.Abstract

universe u

variable {ι : Type u} [DecidableEq ι]

/-- A lossy guarded move: `u` sends `t = shiftAmount c f u v`; `v` receives `deliver t ≤ t`. -/
def lossyShift (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) (u v : ι) : ι → Nat :=
  fun k =>
    if k = u then f u - shiftAmount c f u v
    else if k = v then f v + min (deliver (shiftAmount c f u v)) (shiftAmount c f u v)
    else f k

theorem lossyShift_giver (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) (u v : ι) :
    lossyShift c deliver f u v u = f u - shiftAmount c f u v := if_pos' rfl

theorem lossyShift_taker (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) {u v : ι} (h : u ≠ v) :
    lossyShift c deliver f u v v =
      f v + min (deliver (shiftAmount c f u v)) (shiftAmount c f u v) :=
  (if_neg' (Ne.symm h)).trans (if_pos' rfl)

theorem lossyShift_other (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) (u v : ι) {k : ι}
    (hu : k ≠ u) (hv : k ≠ v) : lossyShift c deliver f u v k = f k :=
  (if_neg' hu).trans (if_neg' hv)

theorem lossyShift_rest (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) (u v : ι)
    (h : shiftAmount c f u v = 0) : lossyShift c deliver f u v = f := by
  funext k
  show (if k = u then f u - shiftAmount c f u v
    else if k = v then f v + min (deliver (shiftAmount c f u v)) (shiftAmount c f u v)
    else f k) = f k
  rw [h, Nat.min_zero]
  by_cases hu : k = u
  · rw [if_pos' hu, hu]; exact Nat.sub_zero _
  · rw [if_neg' hu]
    by_cases hv : k = v
    · rw [if_pos' hv, hv]; exact Nat.add_zero _
    · rw [if_neg' hv]

/-- What one lossy move loses in transit. -/
def lost (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) (u v : ι) : Nat :=
  shiftAmount c f u v - min (deliver (shiftAmount c f u v)) (shiftAmount c f u v)

/-- **Loss ledger**: `total after + lost = total before`. -/
theorem lossy_ledger {L : List ι} (hL : L.Nodup) (c : Nat) (deliver : Nat → Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (lossyShift c deliver f u v) + lost c deliver f u v = sumOver L f := by
  by_cases huv : u = v
  · have h0 : shiftAmount c f u v = 0 := by rw [huv, shiftAmount_self]
    unfold lost
    rw [lossyShift_rest c deliver f u v h0, h0, Nat.zero_sub, Nat.add_zero]
  have hupd := sumOver_update_two (g := lossyShift c deliver f u v) hL hu hv huv
    (fun k => lossyShift_other c deliver f u v)
  have ht := shiftAmount_le c f u v
  have hm := Nat.min_le_right (deliver (shiftAmount c f u v)) (shiftAmount c f u v)
  unfold lost
  rw [lossyShift_giver, lossyShift_taker c deliver f huv] at hupd
  omega

/-- A lossy move never raises the total. -/
theorem lossy_total_le {L : List ι} (hL : L.Nodup) (c : Nat) (deliver : Nat → Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    sumOver L (lossyShift c deliver f u v) ≤ sumOver L f := by
  have := lossy_ledger hL c deliver f hu hv
  omega

/-- **The floor survives losses**: a lossy move leaves an account at or above the floor if it was
    there before, whatever the other accounts hold. -/
theorem lossy_floor (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) (u v : ι) {k : ι}
    (h : c ≤ f k) : c ≤ lossyShift c deliver f u v k := by
  have hs := shiftAmount_le_surplus c f u v
  show c ≤ (if k = u then _ else if k = v then _ else f k)
  by_cases hku : k = u
  · rw [if_pos' hku]; rw [hku] at h; omega
  · rw [if_neg' hku]
    by_cases hkv : k = v
    · rw [if_pos' hkv]; rw [hkv] at h; omega
    · rw [if_neg' hkv]; exact h

/-- Sending `t`, at most half the gap, lowers the sum of the two squares by at least `2 t²`, whatever
    part `d ≤ t` arrives. -/
theorem lossy_pair_descent {x y t d : Nat} (h : 2 * t ≤ x - y) (hd : d ≤ t) :
    (x - t) * (x - t) + (y + d) * (y + d) + 2 * t * t ≤ x * x + y * y := by
  have h1 := sq_shift_identity x y t h
  have h2 : (y + d) * (y + d) ≤ (y + t) * (y + t) :=
    Nat.mul_le_mul (Nat.add_le_add_left hd y) (Nat.add_le_add_left hd y)
  omega

/-! ## Lossy sharing settles

The measure is `Σ_i Σ_j max (g i) (g j)`, where `g` is what each account holds above the floor. A
transfer of `t` lowers it by at least `2 t`, and it is at most `2 n Σ g`. -/

/-- Lossy moves one after another, each with its own loss. -/
def lossyRun (c : Nat) : List (ι × ι × (Nat → Nat)) → (ι → Nat) → (ι → Nat)
  | [], f => f
  | (u, v, deliver) :: rest, f => lossyRun c rest (lossyShift c deliver f u v)

/-- All that is sent along a lossy run, what is lost included. -/
def lossySent (c : Nat) : List (ι × ι × (Nat → Nat)) → (ι → Nat) → Nat
  | [], _ => 0
  | (u, v, deliver) :: rest, f =>
      shiftAmount c f u v + lossySent c rest (lossyShift c deliver f u v)

/-- Every line of the list joins two accounts of `L`. -/
def Within (L : List ι) (es : List (ι × ι × (Nat → Nat))) : Prop := ∀ e ∈ es, e.1 ∈ L ∧ e.2.1 ∈ L

omit [DecidableEq ι] in
theorem Within.head {L : List ι} {u v : ι} {deliver : Nat → Nat}
    {rest : List (ι × ι × (Nat → Nat))} (h : Within L ((u, v, deliver) :: rest)) :
    (u ∈ L ∧ v ∈ L) ∧ Within L rest :=
  ⟨h (u, v, deliver) (List.mem_cons.mpr (Or.inl rfl)),
    fun e he => h e (List.mem_cons.mpr (Or.inr he))⟩

/-- An account at or above the floor stays there along a whole lossy run. -/
theorem lossyRun_floor (c : Nat) {i : ι} : ∀ (es : List (ι × ι × (Nat → Nat))) (f : ι → Nat),
    c ≤ f i → c ≤ lossyRun c es f i
  | [], _, h => h
  | (u, v, deliver) :: rest, f, h => lossyRun_floor c rest _ (lossy_floor c deliver f u v h)

/-- `Σ_i Σ_j max (g i) (g j)`, over all ordered pairs. -/
def pairMax (L : List ι) (g : ι → Nat) : Nat :=
  sumOver L (fun j => sumOver L (fun i => max (g i) (g j)))

theorem sum_two_drop {L : List ι} (hL : L.Nodup) (F G : ι → Nat) (r : Nat) {u v : ι}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (away : ∀ k, k ≠ u → k ≠ v → G k ≤ F k)
    (two : G u + G v + r ≤ F u + F v) : sumOver L G + r ≤ sumOver L F := by
  have key : ∀ H : ι → Nat, H u = F u → H v = F v → (∀ k, k ≠ u → k ≠ v → H k = G k) →
      (∀ k, H k ≤ F k) → sumOver L G + r ≤ sumOver L F := by
    intro H e1 e2 e3 e4
    have h := sumOver_update_two hL hu hv huv (f := H) (g := G) (fun k a b => (e3 k a b).symm)
    have le := sumOver_le L (f := H) (g := F) (fun k _ => e4 k)
    rw [e1, e2] at h
    omega
  refine key (fun k => if k = u then F u else if k = v then F v else G k) (if_pos' rfl)
    ((if_neg' (Ne.symm huv)).trans (if_pos' rfl))
    (fun k a b => (if_neg' a).trans (if_neg' b)) (fun k => ?_)
  show (if k = u then F u else if k = v then F v else G k) ≤ F k
  by_cases hku : k = u
  · rw [if_pos' hku, hku]; exact Nat.le_refl _
  · rw [if_neg' hku]
    by_cases hkv : k = v
    · rw [if_pos' hkv, hkv]; exact Nat.le_refl _
    · rw [if_neg' hkv]; exact away k hku hkv

-- Two values `p, q` become `p', q'`, where `p' + t = p` and `q' ≤ p'` and `q' ≤ q + t`.
theorem pairMax_drop {L : List ι} (hL : L.Nodup) {f g : ι → Nat} {u v : ι} {t : Nat}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (ho : ∀ k, k ≠ u → k ≠ v → g k = f k)
    (h1 : g u + t = f u) (h2 : g v ≤ g u) (h3 : g v ≤ f v + t) :
    pairMax L g + 2 * t ≤ pairMax L f := by
  have closer : ∀ z, max (g u) z + max (g v) z ≤ max (f u) z + max (f v) z := fun z => by
    simp only [Nat.max_def]
    repeat' split
    all_goals omega
  have row : ∀ z r, max (g u) z + max (g v) z + r ≤ max (f u) z + max (f v) z →
      sumOver L (fun i => max (g i) z) + r ≤ sumOver L (fun i => max (f i) z) := fun z r h =>
    sum_two_drop hL _ _ r hu hv huv (fun k hku hkv => by
      show max (g k) z ≤ max (f k) z
      rw [ho k hku hkv]; exact Nat.le_refl _) h
  have r1 := row (g u) t (by simp only [Nat.max_def]; repeat' split
                             all_goals omega)
  have r2 := row (g v) t (by simp only [Nat.max_def]; repeat' split
                             all_goals omega)
  have cols : sumOver L (fun i => max (f i) (g u)) + sumOver L (fun i => max (f i) (g v)) ≤
      sumOver L (fun i => max (f i) (f u)) + sumOver L (fun i => max (f i) (f v)) := by
    rw [← sumOver_add, ← sumOver_add]
    refine sumOver_le L (fun i _ => ?_)
    show max (f i) (g u) + max (f i) (g v) ≤ max (f i) (f u) + max (f i) (f v)
    rw [Nat.max_comm (f i), Nat.max_comm (f i), Nat.max_comm (f i), Nat.max_comm (f i)]
    exact closer (f i)
  exact sum_two_drop hL (fun j => sumOver L (fun i => max (f i) (f j)))
    (fun j => sumOver L (fun i => max (g i) (g j))) (2 * t) hu hv huv
    (fun k hku hkv => by
      show sumOver L (fun i => max (g i) (g k)) ≤ sumOver L (fun i => max (f i) (f k))
      rw [ho k hku hkv]; exact row (f k) 0 (closer (f k)))
    (by
      show sumOver L (fun i => max (g i) (g u)) + sumOver L (fun i => max (g i) (g v)) + 2 * t ≤
        sumOver L (fun i => max (f i) (f u)) + sumOver L (fun i => max (f i) (f v))
      omega)

omit [DecidableEq ι] in
theorem pairMax_le (L : List ι) (g : ι → Nat) : pairMax L g ≤ 2 * (L.length * sumOver L g) := by
  have h : pairMax L g ≤ sumOver L (fun j => sumOver L g + L.length * g j) := by
    refine sumOver_le L (fun j _ => ?_)
    rw [← sumOver_const L (g j), ← sumOver_add]
    exact sumOver_le L (fun i _ => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩)
  rw [sumOver_add, sumOver_const, sumOver_mul_left] at h
  omega

/-- **One lossy move of `t` lowers `Σ_i Σ_j max` by at least `2 t`**, counted on what each account
    holds above the floor. -/
theorem pairMax_lossyShift {L : List ι} (hL : L.Nodup) (c : Nat) (deliver : Nat → Nat)
    (f : ι → Nat) {u v : ι} (hu : u ∈ L) (hv : v ∈ L) :
    pairMax L (fun i => lossyShift c deliver f u v i - c) + 2 * shiftAmount c f u v ≤
      pairMax L (fun i => f i - c) := by
  rcases Nat.eq_zero_or_pos (shiftAmount c f u v) with h0 | hp
  · rw [lossyShift_rest c deliver f u v h0, h0]; exact Nat.le_refl _
  · have huv : u ≠ v := fun e => by rw [e, shiftAmount_self] at hp; exact Nat.lt_irrefl 0 hp
    have ht := two_shiftAmount_le_gap c f u v
    have hs := shiftAmount_le_surplus c f u v
    have hd := Nat.min_le_right (deliver (shiftAmount c f u v)) (shiftAmount c f u v)
    refine pairMax_drop hL hu hv huv (fun k a b => ?_) ?_ ?_ ?_
    · show lossyShift c deliver f u v k - c = f k - c
      rw [lossyShift_other c deliver f u v a b]
    · show lossyShift c deliver f u v u - c + shiftAmount c f u v = f u - c
      rw [lossyShift_giver]; omega
    · show lossyShift c deliver f u v v - c ≤ lossyShift c deliver f u v u - c
      rw [lossyShift_giver, lossyShift_taker c deliver f huv]; omega
    · show lossyShift c deliver f u v v - c ≤ f v - c + shiftAmount c f u v
      rw [lossyShift_taker c deliver f huv]; omega

theorem lossyRun_linear {L : List ι} (hL : L.Nodup) (c : Nat) :
    ∀ (es : List (ι × ι × (Nat → Nat))) (f : ι → Nat), Within L es →
      2 * lossySent c es f + pairMax L (fun i => lossyRun c es f i - c) ≤
        pairMax L (fun i => f i - c)
  | [], f, _ => by
      show 2 * 0 + pairMax L (fun i => f i - c) ≤ pairMax L (fun i => f i - c)
      omega
  | (u, v, deliver) :: rest, f, h => by
      have ih := lossyRun_linear hL c rest (lossyShift c deliver f u v) h.head.2
      have hd := pairMax_lossyShift hL c deliver f h.head.1.1 h.head.1.2
      show 2 * (shiftAmount c f u v + lossySent c rest (lossyShift c deliver f u v)) +
        pairMax L (fun i => lossyRun c rest (lossyShift c deliver f u v) i - c) ≤ _
      omega

/-- **All that is ever sent is at most `n · Σ (f i ∸ c)`**, in any order and whatever is lost: the
    number of accounts times what they hold above the floor at the start. -/
theorem lossySent_le_above {L : List ι} (hL : L.Nodup) (c : Nat)
    (es : List (ι × ι × (Nat → Nat))) (f : ι → Nat) (h : Within L es) :
    lossySent c es f ≤ L.length * sumOver L (fun i => f i - c) := by
  have h1 := lossyRun_linear hL c es f h
  have h2 := pairMax_le L (fun i => f i - c)
  omega

/-- The state after `k` rounds, each of them a list of lossy moves. -/
def lossyAfter (c : Nat) (rounds : Nat → List (ι × ι × (Nat → Nat))) (f : ι → Nat) :
    Nat → (ι → Nat)
  | 0 => f
  | k + 1 => lossyRun c (rounds k) (lossyAfter c rounds f k)

/-- All that is sent in the first `k` rounds. -/
def sentSoFar (c : Nat) (rounds : Nat → List (ι × ι × (Nat → Nat))) (f : ι → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sentSoFar c rounds f k + lossySent c (rounds k) (lossyAfter c rounds f k)

theorem sentSoFar_linear {L : List ι} (hL : L.Nodup) (c : Nat)
    (rounds : Nat → List (ι × ι × (Nat → Nat))) (f : ι → Nat) (h : ∀ k, Within L (rounds k)) :
    ∀ k, 2 * sentSoFar c rounds f k + pairMax L (fun i => lossyAfter c rounds f k i - c) ≤
      pairMax L (fun i => f i - c)
  | 0 => by
      show 2 * 0 + pairMax L (fun i => f i - c) ≤ pairMax L (fun i => f i - c)
      omega
  | k + 1 => by
      have ih := sentSoFar_linear hL c rounds f h k
      have g := lossyRun_linear hL c (rounds k) (lossyAfter c rounds f k) (h k)
      show 2 * (sentSoFar c rounds f k + lossySent c (rounds k) (lossyAfter c rounds f k)) +
        pairMax L (fun i => lossyRun c (rounds k) (lossyAfter c rounds f k) i - c) ≤ _
      omega

/-- How many of the first `k` rounds send anything. -/
def busyRounds (c : Nat) (rounds : Nat → List (ι × ι × (Nat → Nat))) (f : ι → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => busyRounds c rounds f k +
      (if 0 < lossySent c (rounds k) (lossyAfter c rounds f k) then 1 else 0)

theorem busyRounds_le_sentSoFar (c : Nat) (rounds : Nat → List (ι × ι × (Nat → Nat)))
    (f : ι → Nat) : ∀ k, busyRounds c rounds f k ≤ sentSoFar c rounds f k
  | 0 => Nat.le_refl 0
  | k + 1 => by
      have ih := busyRounds_le_sentSoFar c rounds f k
      show busyRounds c rounds f k +
        (if 0 < lossySent c (rounds k) (lossyAfter c rounds f k) then 1 else 0) ≤
        sentSoFar c rounds f k + lossySent c (rounds k) (lossyAfter c rounds f k)
      by_cases h : 0 < lossySent c (rounds k) (lossyAfter c rounds f k)
      · rw [if_pos' h]; omega
      · rw [if_neg' h]; omega

/-- **Lossy sharing settles**: however many rounds there are, and whatever each of them does and
    loses, at most `n · Σ (f i ∸ c)` of them send anything. -/
theorem busyRounds_le_above {L : List ι} (hL : L.Nodup) (c : Nat)
    (rounds : Nat → List (ι × ι × (Nat → Nat))) (f : ι → Nat) (h : ∀ k, Within L (rounds k))
    (k : Nat) : busyRounds c rounds f k ≤ L.length * sumOver L (fun i => f i - c) := by
  have h1 := busyRounds_le_sentSoFar c rounds f k
  have h2 := sentSoFar_linear hL c rounds f h k
  have h3 := pairMax_le L (fun i => f i - c)
  omega

theorem lossyRun_of_sent_zero (c : Nat) : ∀ (es : List (ι × ι × (Nat → Nat))) (f : ι → Nat),
    lossySent c es f = 0 → lossyRun c es f = f ∧ ∀ e ∈ es, shiftAmount c f e.1 e.2.1 = 0
  | [], _, _ => ⟨rfl, fun _ he => nomatch he⟩
  | (u, v, deliver) :: rest, f, h => by
      have h' : shiftAmount c f u v + lossySent c rest (lossyShift c deliver f u v) = 0 := h
      have hs : shiftAmount c f u v = 0 := by omega
      have e := lossyShift_rest c deliver f u v hs
      have ih := lossyRun_of_sent_zero c rest f (by rw [e] at h'; omega)
      refine ⟨(show lossyRun c rest (lossyShift c deliver f u v) = f by rw [e]; exact ih.1),
        fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      · exact ih.2 x hx

theorem lossyRun_of_idle (c : Nat) : ∀ (es : List (ι × ι × (Nat → Nat))) (f : ι → Nat),
    (∀ e ∈ es, shiftAmount c f e.1 e.2.1 = 0) → lossyRun c es f = f
  | [], _, _ => rfl
  | (u, v, deliver) :: rest, f, h => by
      show lossyRun c rest (lossyShift c deliver f u v) = f
      rw [lossyShift_rest c deliver f u v (h (u, v, deliver) (List.mem_cons.mpr (Or.inl rfl)))]
      exact lossyRun_of_idle c rest f (fun e he => h e (List.mem_cons.mpr (Or.inr he)))

/-- **A round that sends nothing comes soon**: whatever each round does and loses, one of the first
    `n · Σ (f i ∸ c) + 1` rounds is such a round. Later rounds on other lines may send again. -/
theorem lossy_rounds_settle {L : List ι} (hL : L.Nodup) (c : Nat)
    (rounds : Nat → List (ι × ι × (Nat → Nat))) (f : ι → Nat) (h : ∀ k, Within L (rounds k)) :
    ∃ k, k ≤ L.length * sumOver L (fun i => f i - c) ∧
      ∀ e ∈ rounds k, shiftAmount c (lossyAfter c rounds f k) e.1 e.2.1 = 0 := by
  have hb := sentSoFar_linear hL c rounds f h (L.length * sumOver L (fun i => f i - c) + 1)
  have hp := pairMax_le L (fun i => f i - c)
  obtain ⟨k, hk, hs⟩ := exists_stall (sentSoFar c rounds f) (fun _ => Nat.le_add_right _ _)
    (L.length * sumOver L (fun i => f i - c) + 1) (by show _ < 0 + _; omega)
  refine ⟨k, Nat.le_of_lt_succ hk, (lossyRun_of_sent_zero c (rounds k) _ ?_).2⟩
  have : sentSoFar c rounds f k + lossySent c (rounds k) (lossyAfter c rounds f k) =
    sentSoFar c rounds f k := hs
  omega

/-- **With the same lines it is the end**: if every round goes through the same lines, with whatever
    losses, the state no longer changes after some round `k ≤ n · Σ (f i ∸ c)`. -/
theorem lossy_rest_is_for_good {L : List ι} (hL : L.Nodup) (c : Nat)
    (rounds : Nat → List (ι × ι × (Nat → Nat))) (f : ι → Nat) (h : ∀ k, Within L (rounds k))
    (same : ∀ j k, ∀ e ∈ rounds j, ∃ e' ∈ rounds k, e'.1 = e.1 ∧ e'.2.1 = e.2.1) :
    ∃ k, k ≤ L.length * sumOver L (fun i => f i - c) ∧
      ∀ m, lossyAfter c rounds f (k + m) = lossyAfter c rounds f k := by
  obtain ⟨k, hk, q⟩ := lossy_rounds_settle hL c rounds f h
  refine ⟨k, hk, fun m => ?_⟩
  induction m with
  | zero => rfl
  | succ m ih =>
      show lossyRun c (rounds (k + m)) (lossyAfter c rounds f (k + m)) = _
      rw [ih]
      refine lossyRun_of_idle c _ _ (fun e he => ?_)
      obtain ⟨e', he', h1, h2⟩ := same (k + m) k e he
      rw [← h1, ← h2]; exact q e' he'

/-! ## Protected accounts -/

/-- One guarded move never lowers anyone but its giver. -/
theorem guardedShift_ge_of_ne (c : Nat) (f : ι → Nat) (u v : ι) {e : ι} (he : e ≠ u) :
    f e ≤ guardedShift c f u v e := by
  by_cases hev : e = v
  · subst hev
    rw [guardedShift_target c f (Ne.symm he)]
    exact Nat.le_add_right _ _
  · rw [guardedShift_other c f u v he hev]
    exact Nat.le_refl _

/-- **Protected accounts**: a sweep never lowers an account that it does not schedule as a giver. -/
theorem protected_never_decreases (c : Nat) (e : ι) :
    ∀ (pairs : List (ι × ι)) (f : ι → Nat), (∀ p ∈ pairs, p.1 ≠ e) → f e ≤ sweep c pairs f e
  | [], _, _ => Nat.le_refl _
  | (u, v) :: rest, f, h => by
      have hu : e ≠ u := fun he => h (u, v) (List.mem_cons.mpr (Or.inl rfl)) he.symm
      have ih := protected_never_decreases c e rest (guardedShift c f u v)
        (fun p hp => h p (List.mem_cons.mpr (Or.inr hp)))
      exact Nat.le_trans (guardedShift_ge_of_ne c f u v hu) ih

/-- Example: sending 14 units over a line that loses one unit in seven delivers 12;
    `(40, 12)` becomes `(26, 24)` and the ledger records 2 lost. -/
theorem ex_lossy :
    [0, 1].map (lossyShift 10 (fun t => t - t / 7) (fun i => if i = 0 then 40 else 12) (0 : Nat) 1)
      = [26, 24] ∧
    lost 10 (fun t => t - t / 7) (fun i => if i = 0 then 40 else 12) (0 : Nat) 1 = 2 := by
  decide

/-- Example: a line that delivers nothing. `(40, 12)` settles at `(13, 12)`, and 27 units are
    lost. -/
theorem ex_lossy_settles :
    [0, 1].map (lossyRun 0 (List.replicate 5 ((0 : Nat), 1, fun _ => 0))
      (fun i => if i = 0 then 40 else 12)) = [13, 12] ∧
    [0, 1].map (lossyRun 0 (List.replicate 6 ((0 : Nat), 1, fun _ => 0))
      (fun i => if i = 0 then 40 else 12)) = [13, 12] := by decide

end CosmicCovenant.Commons
