/-!
# Iteration and stabilisation

`iter T k x` applies a self-map `k` times. If every application either lowers an
`ℕ`-valued potential (by at least `m`) or fixes the point, a fixed point is reached within a
bound computed from the potential — this is the well-foundedness of `ℕ`, packaged once and
reused by every convergence result. Also: a non-decreasing sequence that grows by less than
`n` over `n` steps must stall somewhere (`exists_stall`).
-/

universe u

namespace CosmicCovenant.Abstract

/-- `iter T k x` applies `T` to `x` exactly `k` times. -/
def iter {X : Type u} (T : X → X) : Nat → X → X
  | 0, x => x
  | k + 1, x => iter T k (T x)

theorem iter_succ' {X : Type u} (T : X → X) :
    ∀ (k : Nat) (x : X), iter T (k + 1) x = T (iter T k x)
  | 0, _ => rfl
  | k + 1, x => iter_succ' T k (T x)

theorem iter_fixed {X : Type u} (T : X → X) {x : X} (hx : T x = x) :
    ∀ k : Nat, iter T k x = x
  | 0 => rfl
  | k + 1 => by
      show iter T k (T x) = x
      rw [hx]
      exact iter_fixed T hx k

/-- A property preserved by `T` is preserved by every iterate of `T`. -/
theorem iter_preserves {X : Type u} (T : X → X) (Q : X → Prop) (hQ : ∀ x, Q x → Q (T x)) :
    ∀ (k : Nat) (x : X), Q x → Q (iter T k x)
  | 0, _, hx => hx
  | k + 1, x, hx => iter_preserves T Q hQ k (T x) (hQ x hx)

/-- A quantity conserved by `T` is conserved by every iterate of `T`. -/
theorem iter_conserves {X : Type u} (T : X → X) (W : X → Nat) (hW : ∀ x, W (T x) = W x) :
    ∀ (k : Nat) (x : X), W (iter T k x) = W x
  | 0, _ => rfl
  | k + 1, x => (iter_conserves T W hW k (T x)).trans (hW x)

/-- A quantity not increased by `T` is not increased by any iterate of `T`. -/
theorem iter_antitone {X : Type u} (T : X → X) (V : X → Nat) (hV : ∀ x, V (T x) ≤ V x) :
    ∀ (k : Nat) (x : X), V (iter T k x) ≤ V x
  | 0, _ => Nat.le_refl _
  | k + 1, x => Nat.le_trans (iter_antitone T V hV k (T x)) (hV x)

/-- **Stabilisation.** If each application of `T` either strictly lowers the `ℕ`-valued
    potential `V` or fixes the point, then from any `x` with `V x ≤ n`, some iterate
    `T^k x` with `k ≤ n` is a fixed point of `T`. -/
theorem stabilises_within_potential {X : Type u} (T : X → X) (V : X → Nat)
    (hT : ∀ x, V (T x) < V x ∨ T x = x) :
    ∀ (n : Nat) (x : X), V x ≤ n → ∃ k, k ≤ n ∧ T (iter T k x) = iter T k x
  | 0, x, hx =>
      match hT x with
      | .inl h => absurd (Nat.lt_of_lt_of_le h hx) (Nat.not_lt_zero _)
      | .inr h => ⟨0, Nat.le_refl 0, h⟩
  | n + 1, x, hx =>
      match hT x with
      | .inl h =>
          let ⟨k, hk, hfix⟩ := stabilises_within_potential T V hT n (T x)
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hx))
          ⟨k + 1, Nat.succ_le_succ hk, hfix⟩
      | .inr h => ⟨0, Nat.zero_le _, h⟩

/-- If each application of `T` lowers `V` by at least `m` or fixes the point, then from any `x`
    with `V x < m (n + 1)`, a fixed point is reached within `n` steps. -/
theorem stabilises_with_drop {X : Type u} (T : X → X) (V : X → Nat) (m : Nat)
    (hT : ∀ x, V (T x) + m ≤ V x ∨ T x = x) :
    ∀ (n : Nat) (x : X), V x < m * (n + 1) → ∃ k, k ≤ n ∧ T (iter T k x) = iter T k x
  | 0, x, hx =>
      match hT x with
      | .inl h => False.elim (by omega)
      | .inr h => ⟨0, Nat.le_refl 0, h⟩
  | n + 1, x, hx =>
      match hT x with
      | .inl h =>
          have e : m * (n + 1 + 1) = m * (n + 1) + m := Nat.mul_succ m (n + 1)
          let ⟨k, hk, hfix⟩ := stabilises_with_drop T V m hT n (T x) (by omega)
          ⟨k + 1, Nat.succ_le_succ hk, hfix⟩
      | .inr h => ⟨0, Nat.zero_le _, h⟩

/-- With a minimum drop of `2`, a fixed point is reached within `V x / 2` steps. -/
theorem stabilises_within_half {X : Type u} (T : X → X) (V : X → Nat)
    (hT : ∀ x, V (T x) + 2 ≤ V x ∨ T x = x) (x : X) :
    ∃ k, k ≤ V x / 2 ∧ T (iter T k x) = iter T k x :=
  stabilises_with_drop T V 2 hT (V x / 2) x (by omega)

/-- **Stall lemma.** A non-decreasing sequence `g` with `g n < g 0 + n` has some index
    `j < n` with `g (j + 1) = g j`. -/
theorem exists_stall (g : Nat → Nat) (hmono : ∀ j, g j ≤ g (j + 1)) :
    ∀ n, g n < g 0 + n → ∃ j, j < n ∧ g (j + 1) = g j
  | 0, h => False.elim (by omega)
  | n + 1, h => by
      by_cases hs : g (n + 1) = g n
      · exact ⟨n, Nat.lt_succ_self n, hs⟩
      · have hm := hmono n
        obtain ⟨j, hj, hjs⟩ := exists_stall g hmono n (by omega)
        exact ⟨j, Nat.lt_succ_of_lt hj, hjs⟩

end CosmicCovenant.Abstract
