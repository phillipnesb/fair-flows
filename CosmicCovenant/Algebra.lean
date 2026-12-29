/-!
# Ordered commutative monoids and permutation-invariant sums

Commutative monoids with a compatible preorder; partially ordered ones with truncated
subtraction; componentwise products; and the finite sum `foldSum`, which does not depend on the
order of its terms.
-/

universe u v

namespace CosmicCovenant

/-- `if c then t else e = t` when `c` holds (stable across Lean versions; choice-free). -/
theorem if_pos' {c : Prop} [h : Decidable c] (hc : c) {α : Sort u} {t e : α} :
    (if c then t else e) = t := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnc => exact absurd hc hnc

/-- `if c then t else e = e` when `c` fails (stable across Lean versions; choice-free). -/
theorem if_neg' {c : Prop} [h : Decidable c] (hnc : ¬c) {α : Sort u} {t e : α} :
    (if c then t else e) = e := by
  cases h with
  | isTrue hc => exact absurd hc hnc
  | isFalse _ => rfl

end CosmicCovenant

namespace CosmicCovenant.Algebra

/-- Commutative monoid with a compatible preorder. -/
class OrderedCommMonoid (α : Type u) extends Add α, Zero α, LE α where
  add_assoc       : ∀ a b c : α, (a + b) + c = a + (b + c)
  add_comm        : ∀ a b : α, a + b = b + a
  zero_add        : ∀ a : α, 0 + a = a
  add_zero        : ∀ a : α, a + 0 = a
  le_refl         : ∀ a : α, a ≤ a
  le_trans        : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  add_le_add_left : ∀ {a b : α} (c : α), a ≤ b → c + a ≤ c + b

/-- Ordered commutative monoid with truncated subtraction: the order is a partial order with
    least element `0`, and `a - b` is the least `c` with `a ≤ c + b`. `a < b` means `a ≤ b` and
    not `b ≤ a`. -/
class OrderedTruncMonoid (α : Type u) extends OrderedCommMonoid α, Sub α, LT α where
  le_antisymm      : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  zero_le          : ∀ a : α, 0 ≤ a
  sub_le_iff       : ∀ {a b c : α}, a - b ≤ c ↔ a ≤ c + b
  lt_iff_le_not_le : ∀ a b : α, a < b ↔ (a ≤ b ∧ ¬(b ≤ a))

theorem OrderedTruncMonoid.sub_eq_zero_of_le {α : Type u} [OrderedTruncMonoid α] {a b : α}
    (h : a ≤ b) : a - b = 0 := by
  apply OrderedTruncMonoid.le_antisymm _ (OrderedTruncMonoid.zero_le _)
  apply OrderedTruncMonoid.sub_le_iff.2
  rw [OrderedCommMonoid.zero_add]
  exact h

theorem OrderedTruncMonoid.sub_le_self_of_le {α : Type u} [OrderedTruncMonoid α] {b s p : α}
    (h : s ≤ p) : (b + s) - p ≤ b :=
  OrderedTruncMonoid.sub_le_iff.2 (OrderedCommMonoid.add_le_add_left b h)

instance : OrderedCommMonoid Nat where
  add_assoc         := Nat.add_assoc
  add_comm          := Nat.add_comm
  zero_add          := Nat.zero_add
  add_zero          := Nat.add_zero
  le_refl           := Nat.le_refl
  le_trans          := Nat.le_trans
  add_le_add_left c := fun h => Nat.add_le_add_left h c

instance : OrderedTruncMonoid Nat where
  le_antisymm      := Nat.le_antisymm
  zero_le          := Nat.zero_le
  sub_le_iff       := Nat.sub_le_iff_le_add
  lt_iff_le_not_le := fun a _ =>
    ⟨fun h => ⟨Nat.le_of_lt h, fun h' => Nat.not_lt.mpr h' h⟩,
      fun h => Nat.lt_of_le_of_ne h.1 (fun e => h.2 (by subst e; exact Nat.le_refl a))⟩

/-- Componentwise structure on a product. -/
instance {α : Type u} {β : Type v} [OrderedCommMonoid α] [OrderedCommMonoid β] :
    OrderedCommMonoid (α × β) where
  add a b             := (a.1 + b.1, a.2 + b.2)
  zero                := (0, 0)
  le a b              := a.1 ≤ b.1 ∧ a.2 ≤ b.2
  add_assoc _ _ _     := Prod.ext (OrderedCommMonoid.add_assoc _ _ _)
                                  (OrderedCommMonoid.add_assoc _ _ _)
  add_comm _ _        := Prod.ext (OrderedCommMonoid.add_comm _ _)
                                  (OrderedCommMonoid.add_comm _ _)
  zero_add _          := Prod.ext (OrderedCommMonoid.zero_add _) (OrderedCommMonoid.zero_add _)
  add_zero _          := Prod.ext (OrderedCommMonoid.add_zero _) (OrderedCommMonoid.add_zero _)
  le_refl _           := ⟨OrderedCommMonoid.le_refl _, OrderedCommMonoid.le_refl _⟩
  le_trans hab hbc    := ⟨OrderedCommMonoid.le_trans hab.1 hbc.1,
                          OrderedCommMonoid.le_trans hab.2 hbc.2⟩
  add_le_add_left c h := ⟨OrderedCommMonoid.add_le_add_left c.1 h.1,
                          OrderedCommMonoid.add_le_add_left c.2 h.2⟩

/-- Componentwise structure on a product. -/
instance {α : Type u} {β : Type v} [OrderedTruncMonoid α] [OrderedTruncMonoid β] :
    OrderedTruncMonoid (α × β) where
  sub a b              := (a.1 - b.1, a.2 - b.2)
  lt a b               := (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∧ ¬(b.1 ≤ a.1 ∧ b.2 ≤ a.2)
  le_antisymm h h'     := Prod.ext (OrderedTruncMonoid.le_antisymm h.1 h'.1)
                                   (OrderedTruncMonoid.le_antisymm h.2 h'.2)
  zero_le _            := ⟨OrderedTruncMonoid.zero_le _, OrderedTruncMonoid.zero_le _⟩
  sub_le_iff           := ⟨fun h => ⟨OrderedTruncMonoid.sub_le_iff.1 h.1,
                                     OrderedTruncMonoid.sub_le_iff.1 h.2⟩,
                           fun h => ⟨OrderedTruncMonoid.sub_le_iff.2 h.1,
                                     OrderedTruncMonoid.sub_le_iff.2 h.2⟩⟩
  lt_iff_le_not_le _ _ := Iff.rfl

section Lemmas

variable {α : Type u} [OrderedCommMonoid α]

theorem add_le_add_right {a b : α} (c : α) (h : a ≤ b) : a + c ≤ b + c := by
  rw [OrderedCommMonoid.add_comm a c, OrderedCommMonoid.add_comm b c]
  exact OrderedCommMonoid.add_le_add_left c h

theorem add_le_add {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  OrderedCommMonoid.le_trans (add_le_add_right c hab) (OrderedCommMonoid.add_le_add_left b hcd)

/-- Left fold of `+` starting at `0`. -/
def foldSum (xs : List α) : α :=
  xs.foldl (· + ·) 0

@[simp]
theorem foldSum_nil : foldSum ([] : List α) = 0 := rfl

private theorem foldl_add_shift (xs : List α) (init : α) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => rw [List.foldl_nil, List.foldl_nil, OrderedCommMonoid.add_zero]
  | cons x rest ih =>
      simp only [List.foldl_cons]
      rw [ih (init + x), ih (0 + x), OrderedCommMonoid.zero_add, OrderedCommMonoid.add_assoc]

@[simp]
theorem foldSum_cons (x : α) (xs : List α) :
    foldSum (x :: xs) = x + foldSum xs := by
  unfold foldSum
  simp only [List.foldl_cons]
  rw [foldl_add_shift, OrderedCommMonoid.zero_add]

/-- A finite sum in a commutative monoid does not depend on the order of its terms. -/
theorem foldSum_perm {xs ys : List α} (hPerm : xs.Perm ys) :
    foldSum xs = foldSum ys := by
  induction hPerm with
  | nil => rfl
  | cons x _ ih => simp only [foldSum_cons, ih]
  | swap x y l =>
      simp only [foldSum_cons]
      rw [← OrderedCommMonoid.add_assoc, OrderedCommMonoid.add_comm y x,
        OrderedCommMonoid.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem foldSum_pointwise_le {ι : Type v} (xs : List ι) (f g : ι → α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    foldSum (xs.map f) ≤ foldSum (xs.map g) := by
  induction xs with
  | nil => exact OrderedCommMonoid.le_refl 0
  | cons x rest ih =>
      simp only [List.map_cons, foldSum_cons]
      exact add_le_add
        (h x (List.mem_cons.mpr (Or.inl rfl)))
        (ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy))))

theorem foldSum_pointwise_eq {ι : Type v} (xs : List ι) (f g : ι → α)
    (h : ∀ x ∈ xs, f x = g x) :
    foldSum (xs.map f) = foldSum (xs.map g) := by
  congr 1
  exact List.map_congr_left h

theorem foldSum_add {ι : Type v} (xs : List ι) (f g : ι → α) :
    foldSum (xs.map (fun x => f x + g x)) = foldSum (xs.map f) + foldSum (xs.map g) := by
  induction xs with
  | nil => exact (OrderedCommMonoid.zero_add 0).symm
  | cons x rest ih =>
      simp only [List.map_cons, foldSum_cons, ih]
      calc (f x + g x) + (foldSum (rest.map f) + foldSum (rest.map g))
          = f x + (g x + (foldSum (rest.map f) + foldSum (rest.map g))) :=
            OrderedCommMonoid.add_assoc _ _ _
        _ = f x + ((g x + foldSum (rest.map f)) + foldSum (rest.map g)) := by
            rw [← OrderedCommMonoid.add_assoc (g x)]
        _ = f x + ((foldSum (rest.map f) + g x) + foldSum (rest.map g)) := by
            rw [OrderedCommMonoid.add_comm (g x)]
        _ = f x + (foldSum (rest.map f) + (g x + foldSum (rest.map g))) := by
            rw [OrderedCommMonoid.add_assoc (foldSum _)]
        _ = (f x + foldSum (rest.map f)) + (g x + foldSum (rest.map g)) :=
            (OrderedCommMonoid.add_assoc _ _ _).symm

/-- Sums over a concatenation split. -/
theorem foldSum_append (xs ys : List α) : foldSum (xs ++ ys) = foldSum xs + foldSum ys := by
  induction xs with
  | nil => exact (OrderedCommMonoid.zero_add _).symm
  | cons x rest ih =>
      rw [List.cons_append, foldSum_cons, foldSum_cons, ih, OrderedCommMonoid.add_assoc]

end Lemmas

end CosmicCovenant.Algebra
