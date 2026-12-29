import CosmicCovenant.Abstract.Sums
import CosmicCovenant.Abstract.Sweep
import CosmicCovenant.Abstract.Profile

/-!
# Reserve (Part IX): who pays for the floor

A sweep keeps every account that is at the floor `c` at the floor (`sweep_floor`). This file is
about accounts that start below it. Here `L` is a list of `n` accounts; it should name each account
once, since the sums count a repeated entry twice.

* **When sharing is enough.** Where every pair may share, repeated sweeps bring everyone to the
  floor, from any start, exactly when the total is at least `n · c`
  (`Abstract.sweep_reaches_floor_iff`), and nobody outside pays. In the end everyone is level, to
  within one unit (`Abstract.sweep_reaches_profile`), though the floor may be reached before
  that (`ex_sharing`). Where only some pairs may share, but chains of them join everyone, a
  larger total is enough (`Abstract.sweep_reaches_floor_of_total`). With a total below `n · c`,
  someone is below `c` however it is shared (`short_total_leaves_someone_below`).
* **The price if nobody gives.** `shortfall L c f = Σ (c ∸ f i)`. Paying each account what it lacks
  (`topUp`) costs the shortfall and puts everyone at the floor (`topUp_ledger`, `topUp_floor`).
  Whatever takes from no account and puts everyone at the floor costs at least as much
  (`shortfall_least`, `short_reserve_leaves_someone_below`).
* **A levy.** Those above the floor pay in proportion to what they hold above it, rounded down
  (`levy`), and an outside backstop pays the rest (`backstopDraw`). Nobody is taken below the floor
  (`levy_le_excess`), everyone ends at or above it (`fund_floor`), and what is added to the total is
  what the backstop pays (`fund_ledger`). In a group whose total is below `n · c` those above the
  floor give up all they hold above it, and the backstop pays the missing `n · c ∸ total`
  (`levy_total_of_short`, `backstopDraw_of_short_total`).
* **Rounding.** A group whose total reaches `n · c` holds enough for its own floor
  (`self_sufficient_iff`), but because every share is rounded down the backstop may still have to
  pay: at most one unit less than there are payers (`levy_total_ge`, `backstopDraw_le`). That can be
  the whole shortfall (`ex_rounding`).
* **Reserves and promises.** Without a levy, a reserve has a greatest floor that it pays in full
  (`largest_kept_floor`), and one unit above that the promise fails (`next_floor_breaks`). With the
  levy the same money can keep a higher floor (`ex_largest_floor`). How long a backstop lasts:
  `backstop_lasts`, `backstop_runs_out`, `backstop_covers_rounds`.
* **Goods that can be copied.** If giving takes nothing from the giver, and an account that copies
  ends with the larger of the two amounts, one holder at the floor is enough, and without one no
  copying from a single holder reaches it (`spread_floor_iff`).

Where the backstop's money comes from is outside this file.

**Credits.** The shortfall is the total poverty gap; the poverty gap index is a member of the family
of Foster, Greer and Thorbecke (Econometrica 52, 761, 1984). The levy is the tax on what is held
above the line that pays the gap (Ravallion 2009, World Bank Policy Research Working Paper 5046,
equation (1), after Anand and Kakwani 1977). Sharing in proportion is the proportional rule of
claims problems (Thomson 2015).
-/

namespace CosmicCovenant.Reserve

open CosmicCovenant CosmicCovenant.Abstract

universe u

variable {ι : Type u}

/-- If one sum is smaller than another, some term is smaller (constructive). -/
theorem exists_lt_of_sumOver_lt (g h : ι → Nat) :
    ∀ L : List ι, sumOver L g < sumOver L h → ∃ i, i ∈ L ∧ g i < h i
  | [], hlt => absurd hlt (Nat.lt_irrefl 0)
  | x :: rest, hlt => by
      rw [sumOver_cons, sumOver_cons] at hlt
      by_cases hx : g x < h x
      · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hx⟩
      · have hrest : sumOver rest g < sumOver rest h := by omega
        obtain ⟨i, hi, hgi⟩ := exists_lt_of_sumOver_lt g h rest hrest
        exact ⟨i, List.mem_cons.mpr (Or.inr hi), hgi⟩

/-- **A short total leaves someone below the floor**: if the total is below `n · c`, some account
    holds less than `c`, however the total is shared. -/
theorem short_total_leaves_someone_below (L : List ι) (c : Nat) (f : ι → Nat)
    (h : sumOver L f < L.length * c) : ∃ i, i ∈ L ∧ f i < c := by
  rw [← sumOver_const L c] at h
  exact exists_lt_of_sumOver_lt f (fun _ => c) L h

/-- Example: floor 10, accounts `(40, 3, 12)`. One guarded move, from the first to the second, puts
    everyone at the floor: `(22, 21, 12)`. -/
theorem ex_sharing :
    [0, 1, 2].map (sweep 10 [((0 : Nat), 1)]
      (fun i => if i = 0 then 40 else if i = 1 then 3 else 12))
      = [22, 21, 12] := by
  decide

/-- What the listed accounts lack, in total: `Σ (c ∸ f i)`. -/
def shortfall (L : List ι) (c : Nat) (f : ι → Nat) : Nat := sumOver L (fun i => c - f i)

/-- Pay each account exactly what it lacks. -/
def topUp (c : Nat) (f : ι → Nat) : ι → Nat := fun i => f i + (c - f i)

/-- After the top-up everyone is at or above the floor. -/
theorem topUp_floor (c : Nat) (f : ι → Nat) (i : ι) : c ≤ topUp c f i := by
  unfold topUp; omega

/-- The top-up takes from no one. -/
theorem topUp_ge (c : Nat) (f : ι → Nat) (i : ι) : f i ≤ topUp c f i := by
  unfold topUp; omega

/-- An account already at the floor receives nothing. -/
theorem topUp_of_le (c : Nat) (f : ι → Nat) {i : ι} (h : c ≤ f i) : topUp c f i = f i := by
  unfold topUp; omega

/-- **What the top-up costs**: `total after = total before + shortfall`. -/
theorem topUp_ledger (L : List ι) (c : Nat) (f : ι → Nat) :
    sumOver L (topUp c f) = sumOver L f + shortfall L c f :=
  sumOver_add L f (fun i => c - f i)

/-- If everyone is already at the floor, the shortfall is zero. -/
theorem shortfall_eq_zero (L : List ι) (c : Nat) (f : ι → Nat) (h : ∀ i ∈ L, c ≤ f i) :
    shortfall L c f = 0 := by
  unfold shortfall
  have hz : ∀ i ∈ L, c - f i = 0 := fun i hi => Nat.sub_eq_zero_of_le (h i hi)
  rw [sumOver_congr L (f := fun i => c - f i) (g := fun _ => 0) hz]
  exact sumOver_zero L

/-- **Reserve ledger**: a reserve `r` that covers the shortfall pays it and keeps the rest;
    accounts plus reserve are conserved. -/
theorem funded_conserves (L : List ι) (c : Nat) (f : ι → Nat) (r : Nat)
    (h : shortfall L c f ≤ r) :
    sumOver L (topUp c f) + (r - shortfall L c f) = sumOver L f + r := by
  rw [topUp_ledger]; omega

/-- **Nothing cheaper works**: any `g` that takes from no listed account and puts every listed
    account at the floor has added at least the shortfall. -/
theorem shortfall_least (L : List ι) (c : Nat) (f g : ι → Nat)
    (hfg : ∀ i ∈ L, f i ≤ g i) (hc : ∀ i ∈ L, c ≤ g i) :
    sumOver L f + shortfall L c f ≤ sumOver L g := by
  rw [← topUp_ledger]
  exact sumOver_le L (fun i hi => by
    have h1 := hfg i hi
    have h2 := hc i hi
    unfold topUp; omega)

/-- **A short reserve breaks the promise**: add less than the shortfall, taking from no one,
    and someone is still below the floor. -/
theorem short_reserve_leaves_someone_below (L : List ι) (c : Nat) (f g : ι → Nat) (r : Nat)
    (hfg : ∀ i ∈ L, f i ≤ g i) (hr : r < shortfall L c f)
    (hg : sumOver L g ≤ sumOver L f + r) : ∃ i, i ∈ L ∧ g i < c := by
  have hlt : sumOver L g < sumOver L (topUp c f) := by rw [topUp_ledger]; omega
  obtain ⟨i, hi, hgi⟩ := exists_lt_of_sumOver_lt g (topUp c f) L hlt
  refine ⟨i, hi, ?_⟩
  have h1 := hfg i hi
  unfold topUp at hgi; omega

/-- **After the top-up everyone stays at the floor**, whatever sweeps of guarded moves follow. -/
theorem topUp_then_sweep_floor [DecidableEq ι] (c : Nat) (pairs : List (ι × ι)) (f : ι → Nat)
    (i : ι) : c ≤ sweep c pairs (topUp c f) i :=
  sweep_lower_bound c pairs (topUp c f) (topUp_floor c f) i

/-! ## A levy in proportion to what each holds above the floor -/

/-- What the listed accounts hold above the floor, in total: `Σ (f i ∸ c)`. -/
def excess (L : List ι) (c : Nat) (f : ι → Nat) : Nat := sumOver L (fun i => f i - c)

theorem sumOver_mul_right (L : List ι) (g : ι → Nat) (m : Nat) :
    sumOver L (fun i => g i * m) = sumOver L g * m := by
  induction L with
  | nil => simp [sumOver_nil]
  | cons x rest ih => rw [sumOver_cons, sumOver_cons, ih, Nat.add_mul]

/-- Rounding down each share never collects more than the whole. -/
theorem sumOver_div_le (L : List ι) (g : ι → Nat) (E : Nat) :
    sumOver L (fun i => g i / E) ≤ sumOver L g / E := by
  rcases Nat.eq_zero_or_pos E with h0 | hE
  · subst h0
    have hz : ∀ i ∈ L, g i / 0 = 0 := fun i _ => Nat.div_zero (g i)
    rw [sumOver_congr L (f := fun i => g i / 0) (g := fun _ => 0) hz, sumOver_zero]
    exact Nat.zero_le _
  · induction L with
    | nil => simp [sumOver_nil]
    | cons x rest ih =>
      rw [sumOver_cons, sumOver_cons]
      have h1 : (g x / E + sumOver rest g / E) * E ≤ g x + sumOver rest g := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
      exact Nat.le_trans (Nat.add_le_add_left ih _) ((Nat.le_div_iff_mul_le hE).mpr h1)

/-- The levy: each account's share of `min shortfall excess`, in proportion to its excess,
    rounded down. Accounts at or below the floor pay nothing. -/
def levy (L : List ι) (c : Nat) (f : ι → Nat) : ι → Nat :=
  fun i => (f i - c) * min (shortfall L c f) (excess L c f) / excess L c f

/-- **No payer is pushed below the floor**: the levy never exceeds what is held above it. -/
theorem levy_le_excess (L : List ι) (c : Nat) (f : ι → Nat) (i : ι) :
    levy L c f i ≤ f i - c := by
  unfold levy
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm (excess L c f)]
  exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

/-- The levy never collects more than is needed, or more than there is above the floor. -/
theorem levy_total_le (L : List ι) (c : Nat) (f : ι → Nat) :
    sumOver L (levy L c f) ≤ min (shortfall L c f) (excess L c f) := by
  have h := sumOver_div_le L (fun i => (f i - c) * min (shortfall L c f) (excess L c f))
    (excess L c f)
  rw [sumOver_mul_right] at h
  rcases Nat.eq_zero_or_pos (excess L c f) with h0 | hE
  · have h' : sumOver L (levy L c f) ≤ 0 := by
      have := h; rw [h0, Nat.div_zero] at this
      unfold levy; rw [h0]; exact this
    omega
  · have e : excess L c f * min (shortfall L c f) (excess L c f) / excess L c f =
        min (shortfall L c f) (excess L c f) := Nat.mul_div_cancel_left _ hE
    have h' : sumOver L (levy L c f) ≤
        excess L c f * min (shortfall L c f) (excess L c f) / excess L c f := h
    rw [e] at h'; exact h'

/-- How many listed accounts hold more than the floor: those who can be asked to pay. -/
def payers (L : List ι) (c : Nat) (f : ι → Nat) : Nat :=
  sumOver L (fun i => if c < f i then 1 else 0)

theorem payers_le (L : List ι) (c : Nat) (f : ι → Nat) : payers L c f ≤ L.length := by
  have h : ∀ i ∈ L, (if c < f i then 1 else 0) ≤ 1 := fun i _ => by
    by_cases hc : c < f i
    · rw [if_pos' hc]; exact Nat.le_refl 1
    · rw [if_neg' hc]; exact Nat.zero_le 1
  have := sumOver_le L h
  rwa [sumOver_const, Nat.mul_one] at this

theorem levy_total_lt (L : List ι) (c : Nat) (f : ι → Nat)
    (hpos : 0 < min (shortfall L c f) (excess L c f)) :
    min (shortfall L c f) (excess L c f) < sumOver L (levy L c f) + payers L c f := by
  have hE : 0 < excess L c f := Nat.lt_of_lt_of_le hpos (Nat.min_le_right _ _)
  have hpt : ∀ i ∈ L, (f i - c) * min (shortfall L c f) (excess L c f) +
      (if c < f i then 1 else 0) ≤
        (levy L c f i + (if c < f i then 1 else 0)) * excess L c f := by
    intro i _
    unfold levy
    have h1 := Nat.div_add_mod ((f i - c) * min (shortfall L c f) (excess L c f)) (excess L c f)
    have h2 := Nat.mod_lt ((f i - c) * min (shortfall L c f) (excess L c f)) hE
    rw [Nat.mul_comm] at h1
    by_cases hc : c < f i
    · rw [if_pos' hc, Nat.add_mul, Nat.one_mul]; omega
    · rw [if_neg' hc, Nat.add_zero, Nat.add_zero]
      have : f i - c = 0 := by omega
      rw [this, Nat.zero_mul]; exact Nat.zero_le _
  have hs := sumOver_le L hpt
  rw [sumOver_add, sumOver_mul_right, sumOver_mul_right, sumOver_add] at hs
  have hp : 0 < payers L c f := by
    rcases Nat.eq_zero_or_pos (payers L c f) with h0 | h
    · exfalso
      have hz : ∀ i ∈ L, f i - c = 0 := by
        intro i hi
        have h3 : (if c < f i then 1 else 0) ≤ payers L c f :=
          le_sumOver_of_mem (fun i => if c < f i then 1 else 0) hi
        rw [h0] at h3
        by_cases hc : c < f i
        · rw [if_pos' hc] at h3; omega
        · omega
      have : excess L c f = 0 := by
        unfold excess
        rw [sumOver_congr L (f := fun i => f i - c) (g := fun _ => 0) hz]
        exact sumOver_zero L
      omega
    · exact h
  rcases Nat.lt_or_ge (min (shortfall L c f) (excess L c f))
      (sumOver L (levy L c f) + payers L c f) with h | h
  · exact h
  · exfalso
    have h4 := Nat.mul_le_mul_right (excess L c f) h
    have h5 : sumOver L (fun i => f i - c) = excess L c f := rfl
    rw [h5, Nat.mul_comm (excess L c f)] at hs
    have h6 : sumOver L (fun i => if c < f i then 1 else 0) = payers L c f := rfl
    rw [h6] at hs
    omega

/-- **What rounding costs**: the levy falls short of `min shortfall excess` by at most one unit less
    than there are payers. -/
theorem levy_total_ge (L : List ι) (c : Nat) (f : ι → Nat) :
    min (shortfall L c f) (excess L c f) ≤ sumOver L (levy L c f) + (payers L c f - 1) := by
  rcases Nat.eq_zero_or_pos (min (shortfall L c f) (excess L c f)) with h0 | hp
  · rw [h0]; exact Nat.zero_le _
  · have := levy_total_lt L c f hp
    omega

/-- **When the group is short as a whole, the levy takes all that is held above the floor.** -/
theorem levy_total_of_short (L : List ι) (c : Nat) (f : ι → Nat)
    (h : excess L c f ≤ shortfall L c f) : sumOver L (levy L c f) = excess L c f := by
  rcases Nat.eq_zero_or_pos (excess L c f) with h0 | hE
  · have := levy_total_le L c f
    have : min (shortfall L c f) (excess L c f) ≤ excess L c f := Nat.min_le_right _ _
    omega
  · have hm : min (shortfall L c f) (excess L c f) = excess L c f := Nat.min_eq_right h
    have hp : ∀ i ∈ L, levy L c f i = f i - c := fun i _ => by
      unfold levy; rw [hm]; exact Nat.mul_div_cancel _ hE
    exact sumOver_congr L hp

/-- One funding round: payers pay the levy, everyone below the floor is lifted to it.
    An account that is not in `L` should be left out of it: the ledger counts only `L`. -/
def fund (L : List ι) (c : Nat) (f : ι → Nat) : ι → Nat :=
  fun i => f i - levy L c f i + (c - f i)

/-- What the outside backstop pays in that round: the shortfall the levy did not cover. -/
def backstopDraw (L : List ι) (c : Nat) (f : ι → Nat) : Nat :=
  shortfall L c f - sumOver L (levy L c f)

/-- **After a funding round everyone is at or above the floor**, payers included. -/
theorem fund_floor (L : List ι) (c : Nat) (f : ι → Nat) (i : ι) : c ≤ fund L c f i := by
  have h := levy_le_excess L c f i
  unfold fund; omega

/-- **Funding ledger**: `total after = total before + backstop draw`. Nothing else enters or
    leaves. -/
theorem fund_ledger (L : List ι) (c : Nat) (f : ι → Nat) :
    sumOver L (fund L c f) = sumOver L f + backstopDraw L c f := by
  have hp : ∀ i ∈ L, fund L c f i + levy L c f i = f i + (c - f i) := fun i _ => by
    have h := levy_le_excess L c f i
    unfold fund; omega
  have h1 : sumOver L (fund L c f) + sumOver L (levy L c f) = sumOver L f + shortfall L c f := by
    rw [← sumOver_add, sumOver_congr L hp, sumOver_add]; rfl
  have h2 := levy_total_le L c f
  have h3 : min (shortfall L c f) (excess L c f) ≤ shortfall L c f := Nat.min_le_left _ _
  unfold backstopDraw; omega

/-- **What the backstop must cover**: the group's own gap `shortfall ∸ excess`, plus rounding, which
    is at most one unit less than there are payers. -/
theorem backstopDraw_le (L : List ι) (c : Nat) (f : ι → Nat) :
    backstopDraw L c f ≤ (shortfall L c f - excess L c f) + (payers L c f - 1) := by
  have h := levy_total_ge L c f
  unfold backstopDraw
  simp only [Nat.min_def] at h
  split at h <;> omega

/-- **When the group is short, the backstop pays exactly the group's gap.** -/
theorem backstopDraw_of_short (L : List ι) (c : Nat) (f : ι → Nat)
    (h : excess L c f ≤ shortfall L c f) :
    backstopDraw L c f = shortfall L c f - excess L c f := by
  unfold backstopDraw; rw [levy_total_of_short L c f h]

/-! ## How long a backstop lasts -/

/-- **A backstop lasts**: if no round draws more than `d` and `rounds · d ≤ R`, the draws of
    all rounds together stay within `R`. -/
theorem backstop_lasts {κ : Type u} (rounds : List κ) (draw : κ → Nat) (d R : Nat)
    (hd : ∀ t ∈ rounds, draw t ≤ d) (hR : rounds.length * d ≤ R) : sumOver rounds draw ≤ R := by
  have h := sumOver_le rounds hd
  rw [sumOver_const] at h
  exact Nat.le_trans h hR

/-- **And no longer**: if every round draws at least `d` and `R < rounds · d`, the backstop cannot
    pay every round in full. -/
theorem backstop_runs_out {κ : Type u} (rounds : List κ) (draw : κ → Nat) (d R : Nat)
    (hd : ∀ t ∈ rounds, d ≤ draw t) (hR : R < rounds.length * d) : R < sumOver rounds draw := by
  have h := sumOver_le rounds (f := fun _ => d) (g := draw) hd
  rw [sumOver_const] at h
  exact Nat.lt_of_lt_of_le hR h

/-! ## Repeated rounds -/

/-- **The rule is idle when no one is in need**: if everyone is at the floor, a funding round
    changes nothing. -/
theorem fund_of_floor (L : List ι) (c : Nat) (f : ι → Nat) (h : ∀ i ∈ L, c ≤ f i) (i : ι)
    (hi : i ∈ L) : fund L c f i = f i := by
  have hz := shortfall_eq_zero L c f h
  have hl : levy L c f i = 0 := by
    unfold levy; rw [hz, Nat.zero_min, Nat.mul_zero, Nat.zero_div]
  have := h i hi
  unfold fund; rw [hl]; omega

/-- **One round is enough**: straight after a funding round nothing is owed, so a second round
    with no shock in between draws nothing from the backstop. -/
theorem backstopDraw_fund (L : List ι) (c : Nat) (f : ι → Nat) :
    backstopDraw L c (fund L c f) = 0 := by
  have hz := shortfall_eq_zero L c (fund L c f) (fun i _ => fund_floor L c f i)
  unfold backstopDraw; rw [hz]; exact Nat.zero_sub _

/-- **Sizing the backstop for many rounds**: `states` lists the accounts as they stand before
    each funding round (after whatever shocks came between). If the group's own gap
    `shortfall ∸ excess` never exceeds `g`, a backstop of `rounds · (g + n)` covers every round. -/
theorem backstop_covers_rounds (L : List ι) (c : Nat) (states : List (ι → Nat)) (g R : Nat)
    (hg : ∀ f ∈ states, shortfall L c f - excess L c f ≤ g)
    (hR : states.length * (g + L.length) ≤ R) :
    sumOver states (fun f => backstopDraw L c f) ≤ R :=
  backstop_lasts states (fun f => backstopDraw L c f) (g + L.length) R
    (fun f hf => by
      have h1 := backstopDraw_le L c f
      have h2 := payers_le L c f
      have h3 := hg f hf
      show backstopDraw L c f ≤ g + L.length
      omega) hR

/-- **A group that is never short as a whole needs only rounding money**: one unit per account
    per round is enough. -/
theorem backstop_covers_rounds_of_not_short (L : List ι) (c : Nat) (states : List (ι → Nat))
    (R : Nat) (hs : ∀ f ∈ states, shortfall L c f ≤ excess L c f)
    (hR : states.length * L.length ≤ R) :
    sumOver states (fun f => backstopDraw L c f) ≤ R :=
  backstop_covers_rounds L c states 0 R
    (fun f hf => by have := hs f hf; omega) (by rw [Nat.zero_add]; exact hR)

/-! ## When a group holds enough for its own floor -/

/-- **The floor ledger**: `total + shortfall = n · c + excess`. -/
theorem total_add_shortfall (L : List ι) (c : Nat) (f : ι → Nat) :
    sumOver L f + shortfall L c f = L.length * c + excess L c f := by
  unfold shortfall excess
  rw [← sumOver_add, ← sumOver_const L c, ← sumOver_add]
  exact sumOver_congr L (fun i _ => by
    show f i + (c - f i) = c + (f i - c)
    omega)

/-- **A group holds enough for its own floor exactly when its total is at least `n · c`**: what is
    held above the floor then covers what is missing below it. -/
theorem self_sufficient_iff (L : List ι) (c : Nat) (f : ι → Nat) :
    shortfall L c f ≤ excess L c f ↔ L.length * c ≤ sumOver L f := by
  have h := total_add_shortfall L c f
  constructor
  · intro hs; omega
  · intro ht; omega

/-- A group whose total reaches `n · c` needs only rounding money from the backstop, at most one
    unit less than there are payers. -/
theorem backstopDraw_le_of_total (L : List ι) (c : Nat) (f : ι → Nat)
    (h : L.length * c ≤ sumOver L f) : backstopDraw L c f ≤ payers L c f - 1 := by
  have h1 := backstopDraw_le L c f
  have h2 := (self_sufficient_iff L c f).mpr h
  omega

/-- **A group below `n · c` draws exactly the missing total.** -/
theorem backstopDraw_of_short_total (L : List ι) (c : Nat) (f : ι → Nat)
    (h : sumOver L f ≤ L.length * c) : backstopDraw L c f = L.length * c - sumOver L f := by
  have h1 := total_add_shortfall L c f
  have h2 : excess L c f ≤ shortfall L c f := by omega
  rw [backstopDraw_of_short L c f h2]; omega

/-! ## Funding, then sharing -/

/-- After a funding round, any sweep of guarded moves keeps everyone at the floor. -/
theorem fund_then_sweep_floor [DecidableEq ι] (L : List ι) (c : Nat) (pairs : List (ι × ι))
    (f : ι → Nat) (i : ι) : c ≤ sweep c pairs (fund L c f) i :=
  sweep_lower_bound c pairs (fund L c f) (fund_floor L c f) i

/-- **Funding, then sharing**: the total has grown by what the backstop paid, and by nothing
    else. -/
theorem fund_then_sweep_total [DecidableEq ι] {L : List ι} (hL : L.Nodup) (c : Nat)
    (pairs : List (ι × ι)) (hS : Supported L pairs) (f : ι → Nat) :
    sumOver L (sweep c pairs (fund L c f)) = sumOver L f + backstopDraw L c f := by
  rw [sweep_sumOver hL c pairs hS, fund_ledger]

/-- Example: floor 10, accounts `(40, 3, 12)`: shortfall 7, excess 32. The levy is `(6, 0, 0)`
    (shares `30·7/32` and `2·7/32`, rounded down), the backstop pays 1, and the accounts
    become `(34, 10, 12)`. -/
theorem ex_levy :
    [0, 1, 2].map (levy [0, 1, 2] 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12))
      = [6, 0, 0] ∧
    backstopDraw [0, 1, 2] 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) = 1 ∧
    [0, 1, 2].map (fund [0, 1, 2] 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12))
      = [34, 10, 12] := by
  decide

/-- Example: rounding can leave the whole shortfall to the backstop. Floor 3, accounts
    `(4, 4, 4, 4, 0)`: the group holds 4 above the floor and lacks 3, every share rounds down to 0,
    and the backstop pays 3, one less than there are payers. -/
theorem ex_rounding :
    [0, 1, 2, 3, 4].map (levy [0, 1, 2, 3, 4] 3 (fun i : Nat => if i = 4 then 0 else 4))
      = [0, 0, 0, 0, 0] ∧
    payers [0, 1, 2, 3, 4] 3 (fun i : Nat => if i = 4 then 0 else 4) = 4 ∧
    backstopDraw [0, 1, 2, 3, 4] 3 (fun i : Nat => if i = 4 then 0 else 4) = 3 := by
  decide

/-- Example: floor 10, accounts `(40, 3, 12)`. The shortfall is 7; after the top-up the accounts
    are `(40, 10, 12)`; a reserve of 20 keeps 13. -/
theorem ex_reserve :
    shortfall [0, 1, 2] 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) = 7 ∧
    [0, 1, 2].map (topUp 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12))
      = [40, 10, 12] ∧
    20 - shortfall [0, 1, 2] 10 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12)
      = 13 := by
  decide

/-! ## Goods that can be copied

Everything above concerns a good that is used up when it is given: what one account gains,
another account or the backstop has paid. Here giving takes nothing from the giver, and what copying
costs is not counted. An account that copies ends with the larger of the two amounts. That fits
copies of one thing in different states of completeness. It does not fit collections of different
things, where what several holders have can add up: they are not treated here. -/

/-- Everyone copies from holder `i`: each account ends with the larger of its own and `i`'s. -/
def spread (f : ι → Nat) (i : ι) : ι → Nat := fun k => max (f k) (f i)

/-- Copying takes from no one. -/
theorem spread_ge (f : ι → Nat) (i k : ι) : f k ≤ spread f i k :=
  Nat.le_max_left _ _

/-- The holder who is copied from keeps exactly what it had. -/
theorem spread_self (f : ι → Nat) (i : ι) : spread f i i = f i := by
  unfold spread; simp only [Nat.max_def]; split <;> rfl

/-- **One holder at the floor is enough**: after copying from it, everyone is at the floor. -/
theorem spread_floor (c : Nat) (f : ι → Nat) (i : ι) (h : c ≤ f i) (k : ι) :
    c ≤ spread f i k :=
  Nat.le_trans h (Nat.le_max_right _ _)

/-- A bound on every account still holds after copying. -/
theorem spread_le (f : ι → Nat) (i : ι) (m : Nat) (h : ∀ k, f k ≤ m) (k : ι) :
    spread f i k ≤ m := by
  have h1 := h k
  have h2 := h i
  unfold spread; simp only [Nat.max_def]; split <;> omega

/-- **Copying from one holder can put everyone at the floor exactly when someone is at it
    already.** -/
theorem spread_floor_iff (L : List ι) (c : Nat) (f : ι → Nat) :
    (∃ i, i ∈ L ∧ ∀ k, k ∈ L → c ≤ spread f i k) ↔ (∃ i, i ∈ L ∧ c ≤ f i) := by
  constructor
  · rintro ⟨i, hi, hall⟩
    have h := hall i hi
    rw [spread_self] at h
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, hc⟩
    exact ⟨i, hi, fun k _ => spread_floor c f i hc k⟩

/-- Copying never lowers the total. -/
theorem spread_total_ge (L : List ι) (f : ι → Nat) (i : ι) :
    sumOver L f ≤ sumOver L (spread f i) :=
  sumOver_le L (fun k _ => spread_ge f i k)

/-- Example: floor 10, accounts `(40, 3, 12)`. Copying from the first puts everyone at 40: the
    total goes from 55 to 120, and the first still holds 40. -/
theorem ex_spread :
    [0, 1, 2].map (spread (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) 0)
      = [40, 40, 40] := by
  decide

/-! ## The largest floor a reserve can pay for by itself, with no levy

The price of a floor never falls when the floor is raised, so a reserve that is too small for one
floor still has a greatest floor that it pays in full. -/

/-- **Raising the floor never lowers its price.** -/
theorem shortfall_mono (L : List ι) {c c' : Nat} (h : c ≤ c') (f : ι → Nat) :
    shortfall L c f ≤ shortfall L c' f :=
  sumOver_le L (fun i _ => Nat.sub_le_sub_right h (f i))

/-- A floor of zero costs nothing. -/
theorem shortfall_zero (L : List ι) (f : ι → Nat) : shortfall L 0 f = 0 :=
  shortfall_eq_zero L 0 f (fun i _ => Nat.zero_le (f i))

/-- A smaller promise is kept whenever a larger one is. -/
theorem kept_of_le (L : List ι) {c c' : Nat} (h : c ≤ c') (f : ι → Nat) (r : Nat)
    (hk : shortfall L c' f ≤ r) : shortfall L c f ≤ r :=
  Nat.le_trans (shortfall_mono L h f) hk

/-- No reserve keeps a floor above what a member holds plus the whole reserve. -/
theorem kept_floor_le (L : List ι) (c : Nat) (f : ι → Nat) (r : Nat) {i : ι} (hi : i ∈ L)
    (hk : shortfall L c f ≤ r) : c ≤ f i + r := by
  have h : c - f i ≤ shortfall L c f := le_sumOver_of_mem (fun j => c - f j) hi
  omega

/-- The greatest floor at most `B` whose shortfall the reserve `r` covers, found by stepping
    down from `B`. -/
def largestFloor (L : List ι) (f : ι → Nat) (r : Nat) : Nat → Nat
  | 0 => 0
  | B + 1 => if shortfall L (B + 1) f ≤ r then B + 1 else largestFloor L f r B

/-- The search never returns a floor above its bound. -/
theorem largestFloor_le (L : List ι) (f : ι → Nat) (r : Nat) (B : Nat) :
    largestFloor L f r B ≤ B := by
  induction B with
  | zero => exact Nat.le_refl 0
  | succ B ih =>
    rcases Nat.lt_or_ge r (shortfall L (B + 1) f) with h | h
    · have e : largestFloor L f r (B + 1) = largestFloor L f r B := if_neg' (Nat.not_le_of_gt h)
      rw [e]; exact Nat.le_succ_of_le ih
    · have e : largestFloor L f r (B + 1) = B + 1 := if_pos' h
      rw [e]; exact Nat.le_refl _

/-- The floor it returns is one the reserve pays in full. -/
theorem largestFloor_kept (L : List ι) (f : ι → Nat) (r : Nat) (B : Nat) :
    shortfall L (largestFloor L f r B) f ≤ r := by
  induction B with
  | zero =>
    have e : largestFloor L f r 0 = 0 := rfl
    rw [e, shortfall_zero]; exact Nat.zero_le r
  | succ B ih =>
    rcases Nat.lt_or_ge r (shortfall L (B + 1) f) with h | h
    · have e : largestFloor L f r (B + 1) = largestFloor L f r B := if_neg' (Nat.not_le_of_gt h)
      rw [e]; exact ih
    · have e : largestFloor L f r (B + 1) = B + 1 := if_pos' h
      rw [e]; exact h

/-- No kept floor up to the bound is greater than the one it returns. -/
theorem largestFloor_greatest (L : List ι) (f : ι → Nat) (r : Nat) (B : Nat) {c : Nat}
    (hc : c ≤ B) (hk : shortfall L c f ≤ r) : c ≤ largestFloor L f r B := by
  induction B with
  | zero =>
    have e : largestFloor L f r 0 = 0 := rfl
    rw [e]; exact hc
  | succ B ih =>
    rcases Nat.lt_or_ge r (shortfall L (B + 1) f) with h | h
    · have e : largestFloor L f r (B + 1) = largestFloor L f r B := if_neg' (Nat.not_le_of_gt h)
      rw [e]
      rcases Nat.lt_or_ge c (B + 1) with hlt | hge
      · exact ih (Nat.le_of_lt_succ hlt)
      · have hcB : c = B + 1 := Nat.le_antisymm hc hge
        rw [hcB] at hk
        exact absurd hk (Nat.not_le_of_gt h)
    · have e : largestFloor L f r (B + 1) = B + 1 := if_pos' h
      rw [e]; exact hc

/-- **Every reserve has a largest floor it pays for by itself.** For a group with at least one
    member, the floor found below the bound `f i + r` is paid in full, and no kept floor of any size
    is greater. -/
theorem largest_kept_floor (L : List ι) (f : ι → Nat) (r : Nat) {i : ι} (hi : i ∈ L) :
    shortfall L (largestFloor L f r (f i + r)) f ≤ r ∧
      ∀ c, shortfall L c f ≤ r → c ≤ largestFloor L f r (f i + r) :=
  ⟨largestFloor_kept L f r (f i + r),
   fun c hk => largestFloor_greatest L f r (f i + r) (kept_floor_le L c f r hi hk) hk⟩

/-- **One unit more and the promise fails**: the reserve does not cover the next floor up. -/
theorem next_floor_breaks (L : List ι) (f : ι → Nat) (r : Nat) {i : ι} (hi : i ∈ L) :
    r < shortfall L (largestFloor L f r (f i + r) + 1) f := by
  rcases Nat.lt_or_ge r (shortfall L (largestFloor L f r (f i + r) + 1) f) with h | h
  · exact h
  · have := (largest_kept_floor L f r hi).2 _ h
    omega

/-- Example: accounts `(40, 3, 12)` and a reserve of 5. A floor of 10 needs 7 and cannot be
    kept. The largest floor the reserve keeps is 8, which costs exactly 5; a floor of 9 costs 6.
    With the levy, a backstop of 5 keeps a floor of 20. -/
theorem ex_largest_floor :
    largestFloor [0, 1, 2] (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) 5 (3 + 5)
      = 8 ∧
    shortfall [0, 1, 2] 8 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) = 5 ∧
    shortfall [0, 1, 2] 9 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) = 6 ∧
    backstopDraw [0, 1, 2] 20 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12)
      = 5 := by
  decide

end CosmicCovenant.Reserve
