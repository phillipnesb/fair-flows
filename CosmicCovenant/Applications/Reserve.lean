import CosmicCovenant.Abstract.Sums
import CosmicCovenant.Abstract.Sweep
import CosmicCovenant.Abstract.Profile

/-!
# Reserve (Part IX): who pays for the floor

Every floor theorem in this library has the form "if everyone starts at or above `c`, everyone
stays at or above `c`". None says what happens when someone starts below. This file answers
that, and states the cost exactly.

* **Sharing alone cannot create a floor.** If the total is below `n · c`, someone is below `c`
  however the total is arranged (`floor_requires_total`, `short_total_leaves_someone_below`).
* **The shortfall is the exact price.** `shortfall L c f = Σ (c ∸ f i)`. Paying each account
  what it lacks (`topUp`) costs exactly the shortfall, puts everyone at the floor, and takes
  from no account (`topUp_ledger`, `topUp_floor`, `topUp_ge`).
* **Nothing cheaper works.** Any arrangement that takes from no account and puts everyone at the
  floor adds at least the shortfall (`shortfall_least`); with less, someone stays below
  (`short_reserve_leaves_someone_below`).
* **The reserve discharges the standing hypothesis.** After `topUp`, every sweep keeps the floor
  (`topUp_then_sweep_floor`), so the rest of the library applies.

* **Filling the reserve.** Those above the floor pay a levy in proportion to what they hold
  above it, rounded down (`levy`). No payer is pushed below the floor (`levy_le_excess`); the
  levy never collects more than is needed (`levy_total_le`); rounding costs at most one unit per
  account (`levy_total_ge`). An outside backstop pays the rest (`backstopDraw`): the group's
  own gap plus that rounding (`backstopDraw_le`), and exactly the gap when the group as a whole
  is short (`backstopDraw_of_short`). After the round everyone is at the floor (`fund_floor`)
  and the ledger is exact (`fund_ledger`).
* **When a group can pay for itself.** `total + shortfall = n · c + excess`
  (`total_add_shortfall`), so a group covers its own floor exactly when its total reaches
  `n · c` (`self_sufficient_iff`); below that the backstop pays exactly the missing total
  (`backstopDraw_of_short_total`). Funding then sharing keeps the floor and an exact ledger
  (`fund_then_sweep_floor`, `fund_then_sweep_total`).
* **Goods that can be copied.** A message, a method or a proof is not used up when given.
  For such a good the floor is reachable exactly when one holder already has it
  (`spread_floor_iff`), and nothing is paid (`spread_self`, `spread_total_ge`).
* **The largest promise a reserve can keep.** Raising the floor never lowers its price
  (`shortfall_mono`), so a smaller promise is kept whenever a larger one is (`kept_of_le`), and
  no reserve keeps a floor above what a member holds plus the whole reserve (`kept_floor_le`).
  Every reserve therefore has a greatest floor it pays in full (`largestFloor`,
  `largest_kept_floor`), and one unit above it the promise fails (`next_floor_breaks`). A
  promise that cannot be kept can always be restated at a size that can.
* **How long a backstop lasts.** `backstop_lasts` and `backstop_runs_out`; over many rounds
  with shocks between them, `backstop_covers_rounds`. With no new shock a second round draws
  nothing (`backstopDraw_fund`), and the rule is idle when no one is in need (`fund_of_floor`).

The floor is therefore a promise kept by named payers (the levy, then the backstop), not a
consequence of the sharing rule. Where the backstop comes from is outside this file.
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

/-- **A floor needs enough in total**: if everyone listed has at least `c`, the total is at
    least `n · c`. -/
theorem floor_requires_total (L : List ι) (c : Nat) (f : ι → Nat) (h : ∀ i ∈ L, c ≤ f i) :
    L.length * c ≤ sumOver L f := by
  rw [← sumOver_const L c]
  exact sumOver_le L h

/-- **Sharing alone cannot create a floor**: with total below `n · c`, someone is below `c`. -/
theorem short_total_leaves_someone_below (L : List ι) (c : Nat) (f : ι → Nat)
    (h : sumOver L f < L.length * c) : ∃ i, i ∈ L ∧ f i < c := by
  rw [← sumOver_const L c] at h
  exact exists_lt_of_sumOver_lt f (fun _ => c) L h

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

/-- **Exact cost**: `total after = total before + shortfall`. -/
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

/-- **The reserve discharges the standing hypothesis**: after the top-up, any sweep of guarded
    moves keeps everyone at the floor. -/
theorem topUp_then_sweep_floor [DecidableEq ι] (c : Nat) (pairs : List (ι × ι)) (f : ι → Nat)
    (i : ι) : c ≤ sweep c pairs (topUp c f) i :=
  sweep_lower_bound c pairs (topUp c f) (topUp_floor c f) i

/-! ## Filling the reserve: a levy in proportion to what each holds above the floor

Chosen by Phil on 2026-12-01: those above the floor pay in proportion to their excess over it;
an outside backstop pays whatever that cannot. -/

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

/-- Rounding down loses less than one unit per account. -/
theorem sumOver_le_mul_div_add (L : List ι) (g : ι → Nat) (E : Nat) (hE : 0 < E) :
    sumOver L g ≤ E * (sumOver L (fun i => g i / E) + L.length) := by
  induction L with
  | nil => simp [sumOver_nil]
  | cons x rest ih =>
    rw [sumOver_cons, sumOver_cons, List.length_cons]
    have hx : g x ≤ E * (g x / E) + E := by
      have h1 := Nat.div_add_mod (g x) E
      have h2 := Nat.mod_lt (g x) hE
      omega
    have e : E * (g x / E + sumOver rest (fun i => g i / E) + (rest.length + 1)) =
        (E * (g x / E) + E) + E * (sumOver rest (fun i => g i / E) + rest.length) := by
      simp only [Nat.mul_add, Nat.mul_one]; omega
    rw [e]; exact Nat.add_le_add hx ih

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

/-- **The levy never collects more than is needed, or more than there is.** -/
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

/-- **Rounding costs less than one unit per account**: the levy falls short of
    `min shortfall excess` by at most the number of accounts. -/
theorem levy_total_ge (L : List ι) (c : Nat) (f : ι → Nat) :
    min (shortfall L c f) (excess L c f) ≤ sumOver L (levy L c f) + L.length := by
  rcases Nat.eq_zero_or_pos (excess L c f) with h0 | hE
  · have : min (shortfall L c f) (excess L c f) ≤ excess L c f := Nat.min_le_right _ _
    omega
  · have h := sumOver_le_mul_div_add L
      (fun i => (f i - c) * min (shortfall L c f) (excess L c f)) (excess L c f) hE
    rw [sumOver_mul_right] at h
    exact Nat.le_of_mul_le_mul_left h hE

/-- **When the group as a whole is short, the levy takes exactly everything above the floor.** -/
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

/-- One funding round: payers pay the levy, everyone below the floor is lifted to it. -/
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

/-- **What the backstop must cover**: the group's own gap `shortfall ∸ excess`, plus at most
    one unit of rounding per account. -/
theorem backstopDraw_le (L : List ι) (c : Nat) (f : ι → Nat) :
    backstopDraw L c f ≤ (shortfall L c f - excess L c f) + L.length := by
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

/-- **And no longer**: if every round draws at least `d` and `R < rounds · d`, the backstop is
    exhausted before the last round. -/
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
    (fun f hf => Nat.le_trans (backstopDraw_le L c f) (Nat.add_le_add_right (hg f hf) _)) hR

/-- **A group that is never short as a whole needs only rounding money**: one unit per account
    per round is enough. -/
theorem backstop_covers_rounds_of_not_short (L : List ι) (c : Nat) (states : List (ι → Nat))
    (R : Nat) (hs : ∀ f ∈ states, shortfall L c f ≤ excess L c f)
    (hR : states.length * L.length ≤ R) :
    sumOver states (fun f => backstopDraw L c f) ≤ R :=
  backstop_covers_rounds L c states 0 R
    (fun f hf => by have := hs f hf; omega) (by rw [Nat.zero_add]; exact hR)

/-! ## When a group can pay for its own floor -/

/-- **The floor ledger**: `total + shortfall = n · c + excess`. -/
theorem total_add_shortfall (L : List ι) (c : Nat) (f : ι → Nat) :
    sumOver L f + shortfall L c f = L.length * c + excess L c f := by
  unfold shortfall excess
  rw [← sumOver_add, ← sumOver_const L c, ← sumOver_add]
  exact sumOver_congr L (fun i _ => by
    show f i + (c - f i) = c + (f i - c)
    omega)

/-- **A group can pay for its own floor exactly when its total is at least `n · c`.** -/
theorem self_sufficient_iff (L : List ι) (c : Nat) (f : ι → Nat) :
    shortfall L c f ≤ excess L c f ↔ L.length * c ≤ sumOver L f := by
  have h := total_add_shortfall L c f
  constructor
  · intro hs; omega
  · intro ht; omega

/-- A group whose total reaches `n · c` needs only rounding money from the backstop. -/
theorem backstopDraw_le_length_of_total (L : List ι) (c : Nat) (f : ι → Nat)
    (h : L.length * c ≤ sumOver L f) : backstopDraw L c f ≤ L.length := by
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

/-- **Funding then sharing has an exact ledger**: the only thing that entered is the backstop
    draw. -/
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
another account or the backstop has paid. A message, a method or a proof is different. The
giver keeps what was given. For such a good the floor needs no payer: one holder at the floor
is enough, and without one no amount of copying helps. -/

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

/-- **Copying cannot create what nobody holds**: a bound on every account still holds after. -/
theorem spread_le (f : ι → Nat) (i : ι) (m : Nat) (h : ∀ k, f k ≤ m) (k : ι) :
    spread f i k ≤ m := by
  have h1 := h k
  have h2 := h i
  unfold spread; simp only [Nat.max_def]; split <;> omega

/-- **A copyable floor is reachable exactly when someone already holds it.** Compare
    `floor_requires_total`: there the whole group's total must reach `n · c`. -/
theorem spread_floor_iff (L : List ι) (c : Nat) (f : ι → Nat) :
    (∃ i, i ∈ L ∧ ∀ k, k ∈ L → c ≤ spread f i k) ↔ (∃ i, i ∈ L ∧ c ≤ f i) := by
  constructor
  · rintro ⟨i, hi, hall⟩
    have h := hall i hi
    rw [spread_self] at h
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, hc⟩
    exact ⟨i, hi, fun k _ => spread_floor c f i hc k⟩

/-- **The ledger does not balance, and nothing was paid**: copying never lowers the total. -/
theorem spread_total_ge (L : List ι) (f : ι → Nat) (i : ι) :
    sumOver L f ≤ sumOver L (spread f i) :=
  sumOver_le L (fun k _ => spread_ge f i k)

/-- Example: floor 10, accounts `(40, 3, 12)`. Copying from the first puts everyone at 40: the
    total goes from 55 to 120, the first still holds 40, and no backstop is drawn. -/
theorem ex_spread :
    [0, 1, 2].map (spread (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) 0)
      = [40, 40, 40] := by
  decide

/-! ## The largest promise a reserve can keep

A floor is a promise, and the reserve is what stands behind it. When the reserve is too small
for the floor that was announced, the choice is not between that floor and none. The price of a
floor grows with the floor, so there is always a greatest floor the reserve pays in full. -/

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

/-- **Every reserve has a largest promise it can keep.** For a group with at least one member,
    the floor found below the bound `f i + r` is paid in full, and no kept floor of any size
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
    kept. The largest floor the reserve keeps is 8, which costs exactly 5; a floor of 9 costs 6. -/
theorem ex_largest_floor :
    largestFloor [0, 1, 2] (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) 5 (3 + 5)
      = 8 ∧
    shortfall [0, 1, 2] 8 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) = 5 ∧
    shortfall [0, 1, 2] 9 (fun i : Nat => if i = 0 then 40 else if i = 1 then 3 else 12) = 6 := by
  decide

end CosmicCovenant.Reserve
