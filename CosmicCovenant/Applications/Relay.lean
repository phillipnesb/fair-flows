import CosmicCovenant.Abstract.Schedules
import CosmicCovenant.Applications.Design

/-!
# Covenant Relay: copy-count rules for store-and-forward messaging (Part V)

A message starts with `L` copies at one radio. When a radio with `x` copies meets a radio with `y`
copies of the same message, it hands over `min (x ∸ 1, halfGap x y)` of them: the library's guarded
move with floor `1`. To a radio with no copy that is `⌊x/2⌋`.

* **Bounded load.** The number of copies stays `L`, in any order of meetings (`copies_conserved`).
* **Keep one.** A meeting does not take a radio's last copy (`holders_keep_copies`).
* **Bounded hand-overs.** In any order, at most `L (L − 1) / 2` meetings move a copy, however many
  radios there are (`handoffs_le_choose`); with fewer radios than copies `handoffs_le` is sharper.
* **No promise to deliver.** With at most `2 ^ k` copies, `k + 2` meetings of `k + 3` radios, the
  addressee among them, can miss the addressee (`halving_misses_soon`). And take any day of meetings
  among more radios than copies, the addressee not among them: one of these radios can meet the
  addressee at the end of every such day, and no copy arrives (`same_day_never_delivers`).
  What other rules can promise is in `Timetable.lean`.
* **Sequence numbers.** `w`-bit numbers that start again at 0 compare correctly while fewer than
  `2^(w−1)` messages separate them (`seqLt_of_lt`).

Failed transmissions, broken radios and the time a message takes are not modelled.

**Credits.** Against a radio with no copy the rule is binary spray and wait: Spyropoulos, Psounis
and Raghavendra (2005), and Definition 4.1 of their paper in IEEE/ACM Trans. Networking 16, 77
(2008). The comparison of sequence numbers is serial number arithmetic (RFC 1982).
-/

namespace CosmicCovenant.Relay

open CosmicCovenant CosmicCovenant.Abstract

universe u

variable {ι : Type u} [DecidableEq ι]

/-- One encounter: radio `u` offers copies of a message to radio `v` (guarded move, floor 1). -/
def encounter (f : ι → Nat) (u v : ι) : ι → Nat := guardedShift 1 f u v

/-- A sequence of encounters, in the order they happen. -/
def encounters (es : List (ι × ι)) (f : ι → Nat) : ι → Nat := sweep 1 es f

/-- **Binary spray-and-wait**: a radio with `x` copies meeting a radio with none hands over
    `⌊x/2⌋` and keeps `x − ⌊x/2⌋`. -/
theorem encounter_binary_spray (f : ι → Nat) {u v : ι} (huv : u ≠ v) (h0 : f v = 0) :
    encounter f u v u = f u - f u / 2 ∧ encounter f u v v = f u / 2 := by
  have ht : shiftAmount 1 f u v = f u / 2 := by
    unfold shiftAmount halfGap
    rw [h0]
    by_cases h2 : 0 + 2 ≤ f u
    · rw [if_pos' h2]; omega
    · rw [if_neg' h2]; omega
  unfold encounter
  rw [guardedShift_source, guardedShift_target 1 f huv, ht, h0]
  exact ⟨rfl, Nat.zero_add _⟩

omit [DecidableEq ι] in
/-- A radio with one copy keeps it. -/
theorem encounter_wait (f : ι → Nat) (u v : ι) (h1 : f u = 1) : shiftAmount 1 f u v = 0 := by
  have := shiftAmount_le_surplus 1 f u v
  omega

/-- **Bounded load**: meetings neither create nor destroy copies. -/
theorem copies_conserved {L : List ι} (hL : L.Nodup) (es : List (ι × ι)) (hS : Supported L es)
    (f : ι → Nat) : sumOver L (encounters es f) = sumOver L f :=
  sweep_sumOver hL 1 es hS f

/-- **A holder keeps one**: whatever the order of meetings, a radio that holds a copy still holds
    one afterwards. -/
theorem holders_keep_copies (es : List (ι × ι)) (f : ι → Nat) (i : ι) (h : 1 ≤ f i) :
    1 ≤ encounters es f i := by
  have := sweep_floor 1 es f i
  rwa [Nat.min_eq_left h] at this

theorem indicator_sq (i : ι) (c : Nat) :
    (fun k => indicator i c k * indicator i c k) = indicator i (c * c) := by
  funext k
  unfold indicator
  by_cases hk : k = i
  · rw [if_pos' hk, if_pos' hk]
  · rw [if_neg' hk, if_neg' hk]

/-- The excess of a fresh message: `L` copies at one of `n` radios gives `E₀ = L² − ⌊L²/n⌋`. -/
theorem excess_fresh {L : List ι} (hL : L.Nodup) {src : ι} (hs : src ∈ L) (copies : Nat) :
    excessPotential L (indicator src copies) =
      copies * copies - copies * copies / L.length := by
  unfold excessPotential sqSumOver
  rw [indicator_sq, sumOver_indicator hL hs, sumOver_indicator hL hs]

/-- **Bounded hand-overs**: in any order of meetings, at most `⌊(L² − ⌊L²/n⌋)/2⌋` of them move
    copies of a message that started with `L` copies at one radio. -/
theorem handoffs_le {L : List ι} (hL : L.Nodup) (s : Nat → ι × ι) (hs : RunSupported L s)
    {src : ι} (hsrc : src ∈ L) (copies t : Nat) :
    productiveCount 1 s (indicator src copies) t ≤
      (copies * copies - copies * copies / L.length) / 2 := by
  rw [← excess_fresh hL hsrc copies]
  exact productiveCount_le hL 1 s hs _ t

omit [DecidableEq ι] in
theorem sumOver_le_sqSumOver (L : List ι) (f : ι → Nat) : sumOver L f ≤ sqSumOver L f :=
  sumOver_le L (fun i _ => by
    show f i ≤ f i * f i
    rcases Nat.eq_zero_or_pos (f i) with h0 | hp
    · rw [h0]; exact Nat.le_refl 0
    · exact Nat.le_mul_of_pos_right _ hp)

theorem productiveCount_le_runSqVolume (c : Nat) (s : Nat → ι × ι) (f : ι → Nat) :
    ∀ t, productiveCount c s f t ≤ runSqVolume c s f t
  | 0 => Nat.le_refl 0
  | t + 1 => by
      have ih := productiveCount_le_runSqVolume c s f t
      show productiveCount c s f t + (if 0 < stepAmount c s f t then 1 else 0) ≤
        runSqVolume c s f t + stepAmount c s f t * stepAmount c s f t
      by_cases hPos : 0 < stepAmount c s f t
      · rw [if_pos' hPos]
        have : 1 ≤ stepAmount c s f t * stepAmount c s f t := Nat.mul_pos hPos hPos
        omega
      · rw [if_neg' hPos]
        omega

theorem handoffs_le_choose_of_support {L : List ι} (hL : L.Nodup) (s : Nat → ι × ι)
    (hs : RunSupported L s) {src : ι} (hsrc : src ∈ L) (copies t : Nat) :
    productiveCount 1 s (indicator src copies) t ≤ (copies * copies - copies) / 2 := by
  have h1 := sqSumOver_run_add_runSqVolume hL 1 s hs (indicator src copies) t
  have h2 := sumOver_le_sqSumOver L (run 1 s (indicator src copies) t)
  rw [run_sumOver hL 1 s hs, sumOver_indicator hL hsrc] at h2
  have h3 : sqSumOver L (indicator src copies) = copies * copies := by
    unfold sqSumOver
    rw [indicator_sq, sumOver_indicator hL hsrc]
  rw [h3] at h1
  have h4 := productiveCount_le_runSqVolume 1 s (indicator src copies) t
  omega

theorem run_productiveCount_congr (c : Nat) {s s' : Nat → ι × ι} (f : ι → Nat) :
    ∀ t, (∀ i, i < t → s i = s' i) →
      run c s f t = run c s' f t ∧ productiveCount c s f t = productiveCount c s' f t
  | 0, _ => ⟨rfl, rfl⟩
  | t + 1, h => by
      have ⟨h1, h2⟩ := run_productiveCount_congr c f t (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h3 := h t (Nat.lt_succ_self t)
      refine ⟨?_, ?_⟩
      · show guardedShift c (run c s f t) (s t).1 (s t).2 = guardedShift c (run c s' f t) _ _
        rw [h1, h3]
      · show productiveCount c s f t + (if 0 < shiftAmount c (run c s f t) (s t).1 (s t).2
            then 1 else 0) = productiveCount c s' f t +
          (if 0 < shiftAmount c (run c s' f t) (s' t).1 (s' t).2 then 1 else 0)
        rw [h1, h2, h3]

/-- **Bounded hand-overs, whatever the number of radios**: in any order of meetings, at most
    `L (L − 1) / 2` of them move copies of a message that started with `L` copies at one radio. New
    radios may keep turning up. -/
theorem handoffs_le_choose (s : Nat → ι × ι) (src : ι) (copies t : Nat) :
    productiveCount 1 s (indicator src copies) t ≤ (copies * copies - copies) / 2 := by
  obtain ⟨L, hL, hS⟩ := exists_support ((src, src) :: (List.range t).map s)
  have hsrc : src ∈ L := (supported_cons hS).1.1
  have hs : RunSupported L (fun i => if i < t then s i else (src, src)) := by
    intro i
    by_cases h : i < t
    · show (if i < t then s i else (src, src)).1 ∈ L ∧ (if i < t then s i else (src, src)).2 ∈ L
      rw [if_pos' h]
      exact (supported_cons hS).2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩)
    · show (if i < t then s i else (src, src)).1 ∈ L ∧ (if i < t then s i else (src, src)).2 ∈ L
      rw [if_neg' h]; exact ⟨hsrc, hsrc⟩
  rw [(run_productiveCount_congr 1 (indicator src copies) t
    (fun i hi => (if_pos' hi : (if i < t then s i else (src, src)) = s i).symm)).2]
  exact handoffs_le_choose_of_support hL _ hs hsrc copies t

/-! ## What the relay cannot promise -/

/-- Does a holder ever meet `d` along these meetings, oldest first, from the copies `f`? -/
def delivered (d : ι) : List (ι × ι) → (ι → Nat) → Bool
  | [], _ => false
  | (u, v) :: rest, f => (decide (v = d) && decide (1 ≤ f u)) || delivered d rest (encounter f u v)

theorem encounters_append (es : List (ι × ι)) : ∀ (ds : List (ι × ι)) (f : ι → Nat),
    encounters (ds ++ es) f = encounters es (encounters ds f)
  | [], _ => rfl
  | (u, v) :: ds, f => encounters_append es ds (encounter f u v)

theorem delivered_append (d : ι) (es : List (ι × ι)) : ∀ (ds : List (ι × ι)) (f : ι → Nat),
    delivered d (ds ++ es) f = (delivered d ds f || delivered d es (encounters ds f))
  | [], _ => rfl
  | (u, v) :: ds, f => by
      show ((_ && _) || delivered d (ds ++ es) (encounter f u v)) = (((_ && _) || _) || _)
      rw [delivered_append d es ds, Bool.or_assoc]; rfl

theorem delivered_of_unmet (d : ι) : ∀ (es : List (ι × ι)) (f : ι → Nat),
    (∀ e ∈ es, e.2 ≠ d) → delivered d es f = false
  | [], _, _ => rfl
  | (u, v) :: es, f, h => by
      have hv : v ≠ d := h (u, v) (List.mem_cons.mpr (Or.inl rfl))
      show ((decide (v = d) && _) || _) = false
      rw [decide_eq_false hv, Bool.false_and, Bool.false_or]
      exact delivered_of_unmet d es _ (fun e he => h e (List.mem_cons.mpr (Or.inr he)))

theorem somebody_has_none {L : List ι} (hL : L.Nodup) (es : List (ι × ι)) (hS : Supported L es)
    {src : ι} (hsrc : src ∈ L) (c : Nat) (few : c < L.length) :
    ∃ j, j ∈ L ∧ encounters es (indicator src c) j = 0 := by
  rcases forall_mem_or_exists (fun i => 1 ≤ encounters es (indicator src c) i) L with h | ⟨j, hj, h⟩
  · have := length_mul_le_sumOver h
    rw [copies_conserved hL es hS, sumOver_indicator hL hsrc] at this
    omega
  · exact ⟨j, hj, by omega⟩

/-- The same day `n` times. -/
def days (day : List (ι × ι)) : Nat → List (ι × ι)
  | 0 => []
  | n + 1 => day ++ days day n

theorem encounters_days (day : List (ι × ι)) : ∀ (n : Nat) (f : ι → Nat),
    encounters (days day n) f = iter (encounters day) n f
  | 0, _ => rfl
  | n + 1, f => by
      show encounters (day ++ days day n) f = iter (encounters day) n (encounters day f)
      rw [encounters_append, encounters_days day n]

/-- **With more radios than copies, some radio never gets one**, however often the same day of
    meetings comes back. -/
theorem left_out_for_good {L : List ι} (hL : L.Nodup) (day : List (ι × ι)) (hS : Supported L day)
    {src : ι} (hsrc : src ∈ L) (c : Nat) (few : c < L.length) :
    ∃ j, j ∈ L ∧ ∀ n, iter (encounters day) n (indicator src c) j = 0 := by
  obtain ⟨k, _, hfix⟩ := sweep_stabilises_excess hL 1 day hS (indicator src c)
  replace hfix : encounters day (iter (encounters day) k (indicator src c)) =
      iter (encounters day) k (indicator src c) := hfix
  have hSk : ∀ n, Supported L (days day n) := by
    intro n
    induction n with
    | zero => intro e he; exact nomatch he
    | succ n ih =>
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hS e h
        · exact ih e h
  obtain ⟨j, hj, hz⟩ := somebody_has_none hL (days day k) (hSk k) hsrc c few
  rw [encounters_days] at hz
  have keep : ∀ n g, 1 ≤ g j → 1 ≤ iter (encounters day) n g j := fun n g h =>
    iter_preserves (encounters day) (fun g => 1 ≤ g j)
      (fun g hg => holders_keep_copies day g j hg) n g h
  refine ⟨j, hj, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos (iter (encounters day) n (indicator src c) j) with h | h
  · exact h
  · exfalso
    -- kept until day `n + k`, which is the settled state, where `j` has none
    have h1 := keep k _ h
    have comm : iter (encounters day) k (iter (encounters day) n (indicator src c)) =
        iter (encounters day) n (iter (encounters day) k (indicator src c)) := by
      have swap : ∀ a g, iter (encounters day) a (encounters day g) =
          encounters day (iter (encounters day) a g) :=
        fun a g => iter_succ' (encounters day) a g
      generalize indicator src c = g
      clear hz h h1 hfix keep hSk
      induction n generalizing g with
      | zero => rfl
      | succ n ih =>
          show iter (encounters day) k (iter (encounters day) n (encounters day g)) =
            iter (encounters day) n (encounters day (iter (encounters day) k g))
          rw [ih, swap]
    rw [comm, iter_fixed (encounters day) hfix n, hz] at h1
    exact absurd h1 (by decide)

/-- **The same day never delivers.** Let `day` be meetings among the radios of `L`, more radios than
    copies, and let `d` be the addressee, outside `L`. Then for some radio `j` of `L`: if
    every day ends with `j` meeting `d`, no copy ever reaches `d`, however often the day comes back.
    Nothing here says that meetings lead from the sender to `j`; the theorem is of interest for a day
    on which they lead to every radio of `L`. -/
theorem same_day_never_delivers {L : List ι} (hL : L.Nodup) (day : List (ι × ι))
    (hS : Supported L day) {src : ι} (hsrc : src ∈ L) (c : Nat) (few : c < L.length)
    {d : ι} (hd : d ∉ L) :
    ∃ j, j ∈ L ∧ ∀ n, delivered d (days (day ++ [(j, d)]) n) (indicator src c) = false := by
  obtain ⟨j, hj, hz⟩ := left_out_for_good hL day hS hsrc c few
  refine ⟨j, hj, fun n => ?_⟩
  have unmet : ∀ e ∈ day, e.2 ≠ d := fun e he q => hd (q ▸ (hS e he).2)
  have go : ∀ n g, (∀ m, iter (encounters day) m g j = 0) →
      delivered d (days (day ++ [(j, d)]) n) g = false := by
    intro n
    induction n with
    | zero => intro g _; rfl
    | succ n ih =>
        intro g hg
        have hj0 : encounters day g j = 0 := hg 1
        have rest : encounter (encounters day g) j d = encounters day g :=
          (guardedShift_eq_self_iff 1 _ j d).2 (by
            have := shiftAmount_le 1 (encounters day g) j d
            omega)
        show delivered d ((day ++ [(j, d)]) ++ days (day ++ [(j, d)]) n) g = false
        rw [List.append_assoc, delivered_append, delivered_of_unmet d day g unmet]
        show (false || ((_ && decide (1 ≤ encounters day g j)) ||
          delivered d (days (day ++ [(j, d)]) n) (encounter (encounters day g) j d))) = false
        rw [rest, ih (encounters day g) (fun m => hg (m + 1)), hj0]
        simp
  exact go n _ hz

/-- The sender 0 meets 1, 2, …, i in turn (oldest first). -/
def meets : Nat → List (Nat × Nat)
  | 0 => []
  | i + 1 => meets i ++ [(0, i + 1)]

theorem meets_beyond (c : Nat) : ∀ i w, i < w → encounters (meets i) (indicator 0 c) w = 0
  | 0, w, h => indicator_ne (by omega) c
  | i + 1, w, h => by
      show encounters (meets i ++ [(0, i + 1)]) (indicator 0 c) w = 0
      rw [encounters_append]
      show encounter (encounters (meets i) (indicator 0 c)) 0 (i + 1) w = 0
      unfold encounter
      rw [guardedShift_other 1 _ 0 (i + 1) (by omega) (by omega)]
      exact meets_beyond c i w (by omega)

theorem sender_halves (c : Nat) : ∀ i m, c ≤ 2 ^ (i + m) →
    encounters (meets i) (indicator 0 c) 0 ≤ 2 ^ m
  | 0, m, h => by
      rw [Nat.zero_add] at h
      show indicator 0 c 0 ≤ 2 ^ m
      rw [indicator_self]; exact h
  | i + 1, m, h => by
      have ih := sender_halves c i (m + 1) (by rw [show i + (m + 1) = i + 1 + m by omega]; exact h)
      have z := meets_beyond c i (i + 1) (Nat.lt_succ_self i)
      show encounters (meets i ++ [(0, i + 1)]) (indicator 0 c) 0 ≤ 2 ^ m
      rw [encounters_append]
      show encounter (encounters (meets i) (indicator 0 c)) 0 (i + 1) 0 ≤ 2 ^ m
      unfold encounter
      rw [guardedShift_source]
      unfold shiftAmount
      rw [z]
      rw [Nat.pow_succ] at ih
      generalize encounters (meets i) (indicator 0 c) 0 = x at ih ⊢
      have p := Nat.two_pow_pos m
      unfold halfGap
      by_cases g : 0 + 2 ≤ x
      · rw [if_pos' g]; omega
      · rw [if_neg' g, Nat.min_zero]; omega

/-- **Halving misses soon.** With at most `2 ^ k` copies, `k + 2` meetings of `k + 3` radios can
    miss the addressee: the sender `0` meets `1, …, k + 1` in turn, and then `k + 1` meets `k +
    2`. -/
theorem halving_misses_soon (c k : Nat) (h : c ≤ 2 ^ k) :
    delivered (k + 2) (meets (k + 1) ++ [(k + 1, k + 2)]) (indicator 0 c) = false := by
  have one := sender_halves c k 0 h
  have z := meets_beyond c k (k + 1) (Nat.lt_succ_self k)
  have none' : encounters (meets (k + 1)) (indicator 0 c) (k + 1) = 0 := by
    show encounters (meets k ++ [(0, k + 1)]) (indicator 0 c) (k + 1) = 0
    rw [encounters_append]
    show encounter (encounters (meets k) (indicator 0 c)) 0 (k + 1) (k + 1) = 0
    unfold encounter
    rw [guardedShift_target 1 _ (by omega), z]
    unfold shiftAmount halfGap
    rw [z, if_neg' (by have : 2 ^ 0 = 1 := rfl; omega), Nat.min_zero]
  have unmet : ∀ i, i < k + 2 → ∀ e ∈ meets i, e.2 ≠ k + 2 := by
    intro i
    induction i with
    | zero => intro _ e he; exact nomatch he
    | succ i ih =>
        intro hi e he
        rcases List.mem_append.mp he with h | h
        · exact ih (by omega) e h
        · rw [List.mem_singleton.mp h]
          show i + 1 ≠ k + 2
          omega
  rw [delivered_append, delivered_of_unmet (k + 2) _ _ (unmet (k + 1) (by omega))]
  show (false || ((_ && decide (1 ≤ encounters (meets (k + 1)) (indicator 0 c) (k + 1))) ||
    false)) = false
  rw [none']
  simp

/-! ## Sequence numbers (serial-number arithmetic) -/

section Seq

variable {w : Nat}

/-- `x` precedes `y` on the `w`-bit sequence circle: they differ, and `y − x` (mod `2^w`) is
    less than half the circle. -/
def seqLt (x y : BitVec w) : Prop := x ≠ y ∧ (y - x).toNat < 2 ^ (w - 1)

instance (x y : BitVec w) : Decidable (seqLt x y) := by
  unfold seqLt
  exact inferInstance

private theorem half_add_half (hw : 1 ≤ w) : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
  cases w with
  | zero => exact absurd hw (by decide)
  | succ k =>
      rw [Nat.add_sub_cancel, Nat.pow_succ]
      omega

/-- **Numbers that start again at 0 compare correctly**: if counter `a` is older than `b` by fewer
    than `2^(w−1)` steps, their `w`-bit registers satisfy `seqLt`, even across wrap-around. -/
theorem seqLt_of_lt {a b : Nat} (hab : a < b) (hgap : b - a < 2 ^ (w - 1)) :
    seqLt (Machine.reg w a) (Machine.reg w b) := by
  have hlt : b - a < 2 ^ w :=
    Nat.lt_of_lt_of_le hgap (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1))
  have hd : (Machine.reg w b - Machine.reg w a).toNat = b - a := by
    rw [← Machine.reg_sub (Nat.le_of_lt hab), Machine.toNat_reg, Nat.mod_eq_of_lt hlt]
  refine ⟨fun he => ?_, by rw [hd]; exact hgap⟩
  rw [he, BitVec.sub_self] at hd
  have : (0#w).toNat = 0 := by rw [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- **Sequence order is asymmetric**: never both `x` before `y` and `y` before `x`. -/
theorem seqLt_asymm {x y : BitVec w} (h : seqLt x y) : ¬seqLt y x := by
  intro h'
  have hx := x.isLt
  have hy := y.isLt
  have hw : 1 ≤ w := Nat.pos_of_ne_zero (by
    intro h0; subst h0
    exact h.1 (BitVec.eq_of_toNat_eq (by
      have : 2 ^ 0 = 1 := rfl
      omega)))
  have hh := half_add_half hw
  have hne : x.toNat ≠ y.toNat := fun e => h.1 (BitVec.eq_of_toNat_eq e)
  rcases Nat.lt_or_ge x.toNat y.toNat with hxy | hxy
  · have e1 : (y - x).toNat = y.toNat - x.toNat := Machine.toNat_sub_of_le (Nat.le_of_lt hxy)
    have e2 : (x - y).toNat = 2 ^ w - y.toNat + x.toNat := by
      rw [Machine.toNat_sub_wrap, Nat.mod_eq_of_lt (by omega)]
    have h1 := h.2
    have h2 := h'.2
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have hxy' : y.toNat < x.toNat := by omega
    have e1 : (x - y).toNat = x.toNat - y.toNat := Machine.toNat_sub_of_le (Nat.le_of_lt hxy')
    have e2 : (y - x).toNat = 2 ^ w - x.toNat + y.toNat := by
      rw [Machine.toNat_sub_wrap, Nat.mod_eq_of_lt (by omega)]
    have h1 := h.2
    have h2 := h'.2
    rw [e2] at h1
    rw [e1] at h2
    omega

theorem not_seqLt_self (x : BitVec w) : ¬seqLt x x := fun h => h.1 rfl

/-- Example: 16-bit sequence number 65535 precedes 2 after wrap-around (3 messages later). -/
theorem ex_seq_wrap : seqLt (65535#16) (2#16) ∧ ¬seqLt (2#16) (65535#16) := by decide

end Seq

/-- Example: 8 copies, met in turn by radios with none, spread 8 → (4,4) → (2,4,2) → … -/
theorem ex_spray :
    [0, 1, 2, 3].map (encounters [((0 : Nat), 1), (0, 2), (1, 3)] (indicator 0 8)) =
      [2, 2, 2, 2] := by decide

end CosmicCovenant.Relay
