import CosmicCovenant.Abstract.Sweep

/-!
# Equivariance under relabelling

For a bijection `σ : ι → κ` with inverse `τ`, sweeps commute with relabelling: running the
relabelled schedule on the relabelled state gives the relabelled result. Totals, potentials,
duplicate-freeness and support are preserved.
-/

universe u

namespace CosmicCovenant.Abstract

open CosmicCovenant.Algebra

section Relabel

variable {ι κ : Type u}
  (σ : ι → κ) (τ : κ → ι) (hστ : ∀ k, σ (τ k) = k) (hτσ : ∀ i, τ (σ i) = i)

include hστ hτσ in
private theorem relabel_eq_iff (k : κ) (u : ι) : k = σ u ↔ τ k = u :=
  ⟨fun h => by rw [h, hτσ], fun h => by rw [← h, hστ]⟩

include hστ hτσ in
theorem shift_relabel [DecidableEq ι] [DecidableEq κ] (f : ι → Nat) (u v : ι) (d : Nat) :
    shift (fun k => f (τ k)) (σ u) (σ v) d = fun k => shift f u v d (τ k) := by
  funext k
  unfold shift
  by_cases hu : τ k = u
  · simp only [if_pos' ((relabel_eq_iff σ τ hστ hτσ k u).2 hu), if_pos' hu, hτσ]
  · by_cases hv : τ k = v
    · simp only [if_neg' (fun h => hu ((relabel_eq_iff σ τ hστ hτσ k u).1 h)), if_neg' hu,
        if_pos' ((relabel_eq_iff σ τ hστ hτσ k v).2 hv), if_pos' hv, hτσ]
    · simp only [if_neg' (fun h => hu ((relabel_eq_iff σ τ hστ hτσ k u).1 h)), if_neg' hu,
        if_neg' (fun h => hv ((relabel_eq_iff σ τ hστ hτσ k v).1 h)), if_neg' hv]

include hτσ in
theorem shiftAmount_relabel (c : Nat) (f : ι → Nat) (u v : ι) :
    shiftAmount c (fun k => f (τ k)) (σ u) (σ v) = shiftAmount c f u v := by
  unfold shiftAmount
  simp only [hτσ]

include hστ hτσ in
theorem guardedShift_relabel [DecidableEq ι] [DecidableEq κ] (c : Nat) (f : ι → Nat) (u v : ι) :
    guardedShift c (fun k => f (τ k)) (σ u) (σ v) = fun k => guardedShift c f u v (τ k) := by
  unfold guardedShift
  rw [shiftAmount_relabel σ τ hτσ]
  exact shift_relabel σ τ hστ hτσ f u v _

include hστ hτσ in
/-- Relabelling the coordinates commutes with sweeps. -/
theorem sweep_relabel [DecidableEq ι] [DecidableEq κ] (c : Nat) :
    ∀ (pairs : List (ι × ι)) (f : ι → Nat),
      sweep c (pairs.map (fun e => (σ e.1, σ e.2))) (fun k => f (τ k)) =
        fun k => sweep c pairs f (τ k)
  | [], _ => rfl
  | (u, v) :: rest, f => by
      show sweep c (rest.map (fun e => (σ e.1, σ e.2)))
          (guardedShift c (fun k => f (τ k)) (σ u) (σ v)) =
        fun k => sweep c rest (guardedShift c f u v) (τ k)
      rw [guardedShift_relabel σ τ hστ hτσ]
      exact sweep_relabel c rest (guardedShift c f u v)

include hτσ in
/-- Relabelling preserves the total. -/
theorem sumOver_relabel (L : List ι) (f : ι → Nat) :
    sumOver (L.map σ) (fun k => f (τ k)) = sumOver L f := by
  unfold sumOver
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  show f (τ (σ i)) = f i
  rw [hτσ]

include hτσ in
/-- Relabelling preserves the quadratic potential. -/
theorem sqSumOver_relabel (L : List ι) (f : ι → Nat) :
    sqSumOver (L.map σ) (fun k => f (τ k)) = sqSumOver L f :=
  sumOver_relabel σ τ hτσ L (fun i => f i * f i)

include hτσ in
theorem nodup_relabel {L : List ι} (hL : L.Nodup) : (L.map σ).Nodup :=
  hL.map σ (fun a b hab e => hab (by rw [← hτσ a, ← hτσ b, e]))

theorem supported_relabel {L : List ι} {pairs : List (ι × ι)} (hS : Supported L pairs) :
    Supported (L.map σ) (pairs.map (fun e => (σ e.1, σ e.2))) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact ⟨List.mem_map.mpr ⟨_, (hS e' he').1, rfl⟩, List.mem_map.mpr ⟨_, (hS e' he').2, rfl⟩⟩

end Relabel

end CosmicCovenant.Abstract
