import CosmicCovenant.Abstract.Sweep
import CosmicCovenant.Abstract.Quadratic

/-!
# Commons (Part VIII): lossy transfers and protected accounts

Two extensions needed by real shared resources.

* **Lossy transfers.** A power line or a pipe delivers less than was sent. `lossyShift` sends the
  guarded amount `t` and delivers `d ≤ t`. The total is no longer conserved, but the ledger is
  exact: `total after + lost = total before`. The floor still holds and each productive move
  still lowers the pair's energy, so sharing still settles.
* **Protected accounts.** An account that is never scheduled as a giver (an ecosystem's share of
  a river, a reserve fund) never decreases, whatever else happens.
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

/-- What one lossy move loses in transit. -/
def lost (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) (u v : ι) : Nat :=
  shiftAmount c f u v - min (deliver (shiftAmount c f u v)) (shiftAmount c f u v)

/-- **Exact loss ledger**: `total after + lost = total before`. -/
theorem lossy_ledger {L : List ι} (hL : L.Nodup) (c : Nat) (deliver : Nat → Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    sumOver L (lossyShift c deliver f u v) + lost c deliver f u v = sumOver L f := by
  have hupd := sumOver_update_two (g := lossyShift c deliver f u v) hL hu hv huv
    (fun k hku hkv => by
      show (if k = u then _ else if k = v then _ else f k) = f k
      rw [if_neg' hku, if_neg' hkv])
  have gu : lossyShift c deliver f u v u = f u - shiftAmount c f u v := by
    show (if u = u then _ else _) = _
    rw [if_pos' rfl]
  have gv : lossyShift c deliver f u v v =
      f v + min (deliver (shiftAmount c f u v)) (shiftAmount c f u v) := by
    show (if v = u then _ else if v = v then _ else _) = _
    rw [if_neg' (Ne.symm huv), if_pos' rfl]
  have ht := shiftAmount_le c f u v
  have hm := Nat.min_le_right (deliver (shiftAmount c f u v)) (shiftAmount c f u v)
  unfold lost
  rw [gu, gv] at hupd
  omega

/-- A lossy network never gains: the total can only fall. -/
theorem lossy_total_le {L : List ι} (hL : L.Nodup) (c : Nat) (deliver : Nat → Nat) (f : ι → Nat)
    {u v : ι} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    sumOver L (lossyShift c deliver f u v) ≤ sumOver L f := by
  have := lossy_ledger hL c deliver f hu hv huv
  omega

/-- **The floor survives losses**: nobody at or above the floor is pushed below it. -/
theorem lossy_floor (c : Nat) (deliver : Nat → Nat) (f : ι → Nat) (h : ∀ i, c ≤ f i) (u v k : ι) :
    c ≤ lossyShift c deliver f u v k := by
  have hs := shiftAmount_le_surplus c f u v
  have hu := h u
  have hv := h v
  have hk := h k
  show c ≤ (if k = u then _ else if k = v then _ else f k)
  by_cases hku : k = u
  · rw [if_pos' hku]; omega
  · rw [if_neg' hku]
    by_cases hkv : k = v
    · rw [if_pos' hkv]; omega
    · rw [if_neg' hkv]; exact hk

/-- **Losses do not stop convergence**: a productive lossy move still lowers the pair's energy. -/
theorem lossy_pair_descent {x y t d : Nat} (ht : 0 < t) (h : 2 * t ≤ x - y) (hd : d ≤ t) :
    (x - t) * (x - t) + (y + d) * (y + d) < x * x + y * y := by
  have h1 := sq_shift_lt ht h
  have h2 : (y + d) * (y + d) ≤ (y + t) * (y + t) :=
    Nat.mul_le_mul (Nat.add_le_add_left hd y) (Nat.add_le_add_left hd y)
  omega

/-- One guarded move never lowers anyone but its giver. -/
theorem guardedShift_ge_of_ne (c : Nat) (f : ι → Nat) (u v : ι) {e : ι} (he : e ≠ u) :
    f e ≤ guardedShift c f u v e := by
  by_cases hev : e = v
  · subst hev
    rw [guardedShift_target c f (Ne.symm he)]
    exact Nat.le_add_right _ _
  · rw [guardedShift_other c f u v he hev]
    exact Nat.le_refl _

/-- **Protected accounts**: an account that is never scheduled as a giver never decreases. -/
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

end CosmicCovenant.Commons
