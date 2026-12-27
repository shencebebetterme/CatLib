/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, OrderedGroup/Orderable, OrderedGroup/Cone, OrderedGroup/ConeConstructions.
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/-!
# Orderable groups

A group is left-orderable when it admits a strict total order that is preserved by multiplication
on the left, and bi-orderable when it admits one that is preserved by multiplication on both
sides.

## Main definitions

* `Group.LeftOrderable G`: the group `G` is left-orderable.
* `Group.BiOrderable G`: the group `G` is bi-orderable.
-/

namespace Group

/-- A group `G` is left-orderable when there is a strict total order on `G` that is invariant
under multiplication on the left: `g < h` implies `f * g < f * h`.

See more: clay-rolfsen-ordered-groups p.8 -/
def LeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧ ∀ f g h : G, lt g h → lt (f * g) (f * h)

/-- A group `G` is bi-orderable when there is a strict total order on `G` that is invariant
under multiplication on the left and on the right: `g < h` implies `f * g < f * h` and
`g * f < h * f`.

See more: clay-rolfsen-ordered-groups p.8 -/
def BiOrderable (G : Type*) [Group G] : Prop :=
  ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧
    (∀ f g h : G, lt g h → lt (f * g) (f * h)) ∧ ∀ f g h : G, lt g h → lt (g * f) (h * f)

end Group

/-!
# Left-invariant strict total orders and positive cones

Elementary facts on a relation `lt` on a group that is a strict total order and is invariant
under multiplication on the left. Everything is stated for a bare relation, so that the lemmas
apply to any packaging of left-orderable groups.

## Main results

* `LeftInvariantOrder.isStrictTotalOrder_of`: a strict total order from irreflexivity,
  transitivity and comparability.
* `LeftInvariantOrder.exists_of_cone`: a subset `P` of a group that is closed under products and
  such that every `g` satisfies exactly one of `g = 1`, `g ∈ P`, `g⁻¹ ∈ P` is the set of the
  elements above `1` for a left-invariant strict total order.
* `LeftInvariantOrder.cone_mul`, `LeftInvariantOrder.cone_trichotomy`: conversely the elements
  above `1` form such a subset.
* `LeftInvariantOrder.eq_one_of_pow_eq_one`: a group with such an order has no torsion.
* `LeftInvariantOrder.exists_rightInvariant`: such an order gives a right-invariant one with the
  same elements above `1`.
-/

namespace CatLib.LeftInvariantOrder

variable {G : Type*} [Group G]

/-- A relation that is irreflexive, transitive and compares any two distinct elements is a
strict total order. -/
theorem isStrictTotalOrder_of {α : Type*} (r : α → α → Prop) (hirr : ∀ a, ¬r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) (htri : ∀ a b, r a b ∨ a = b ∨ r b a) :
    IsStrictTotalOrder α r where
  trichotomous a b h1 h2 := by
    rcases htri a b with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2
  irrefl := hirr
  trans := htrans

/-- A subset `P` of a group that is closed under products and such that every element `g`
satisfies exactly one of `g = 1`, `g ∈ P`, `g⁻¹ ∈ P` defines a strict total order invariant
under multiplication on the left, for which `g` is below `h` when `g⁻¹ * h ∈ P`. -/
theorem exists_of_cone (P : Set G) (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P)
    (htri : ∀ g : G, (g = 1 ∧ g ∉ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∈ P ∧ g⁻¹ ∉ P) ∨
      (g ≠ 1 ∧ g ∉ P ∧ g⁻¹ ∈ P)) :
    ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧
      (∀ f g h : G, lt g h → lt (f * g) (f * h)) ∧ ∀ g h : G, lt g h ↔ g⁻¹ * h ∈ P := by
  refine ⟨fun g h => g⁻¹ * h ∈ P, isStrictTotalOrder_of _ ?_ ?_ ?_, ?_, fun _ _ => Iff.rfl⟩
  · intro a h
    rw [inv_mul_cancel] at h
    rcases htri 1 with h' | h' | h'
    · exact h'.2.1 h
    · exact h'.1 rfl
    · exact h'.1 rfl
  · intro a b c hab hbc
    have h := hmul _ hab _ hbc
    rwa [mul_assoc, mul_inv_cancel_left] at h
  · intro a b
    rcases htri (a⁻¹ * b) with h | h | h
    · exact Or.inr (Or.inl (inv_mul_eq_one.mp h.1))
    · exact Or.inl h.2.1
    · refine Or.inr (Or.inr ?_)
      have h2 := h.2.2
      rwa [mul_inv_rev, inv_inv] at h2
  · intro f g h hgh
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- For a left-invariant relation on a group, `1` is below `g⁻¹` exactly when `g` is
below `1`. -/
theorem one_lt_inv_iff {lt : G → G → Prop}
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) (g : G) : lt 1 g⁻¹ ↔ lt g 1 := by
  constructor
  · intro h
    have h1 := hl g _ _ h
    rwa [mul_one, mul_inv_cancel] at h1
  · intro h
    have h1 := hl g⁻¹ _ _ h
    rwa [inv_mul_cancel, mul_one] at h1

/-- The elements above `1` for a left-invariant transitive relation on a group are closed
under products. -/
theorem cone_mul {lt : G → G → Prop} [IsTrans G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) {a b : G} (ha : lt 1 a) (hb : lt 1 b) :
    lt 1 (a * b) := by
  have h1 : lt (a * 1) (a * b) := hl a 1 b hb
  rw [mul_one] at h1
  exact IsTrans.trans _ _ _ ha h1

/-- For a left-invariant strict total order on a group, every element `g` satisfies exactly one
of `g = 1`, `1 < g`, `1 < g⁻¹`. -/
theorem cone_trichotomy {lt : G → G → Prop} [IsStrictTotalOrder G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) (g : G) :
    (g = 1 ∧ ¬lt 1 g ∧ ¬lt 1 g⁻¹) ∨ (g ≠ 1 ∧ lt 1 g ∧ ¬lt 1 g⁻¹) ∨
      (g ≠ 1 ∧ ¬lt 1 g ∧ lt 1 g⁻¹) := by
  have hirr : ∀ a, ¬lt a a := fun a => Std.Irrefl.irrefl (r := lt) a
  have htr : ∀ a b c, lt a b → lt b c → lt a c := fun a b c => IsTrans.trans (r := lt) a b c
  rw [one_lt_inv_iff hl]
  by_cases h1 : lt 1 g
  · refine Or.inr (Or.inl ⟨?_, h1, fun h2 => hirr _ (htr _ _ _ h1 h2)⟩)
    rintro rfl
    exact hirr _ h1
  · by_cases h2 : lt g 1
    · refine Or.inr (Or.inr ⟨?_, h1, h2⟩)
      rintro rfl
      exact hirr _ h2
    · exact Or.inl ⟨(Std.Trichotomous.trichotomous (r := lt) _ _ h1 h2).symm, h1, h2⟩

/-- For a left-invariant transitive relation on a group, the positive powers of an element
above `1` are above `1`. -/
theorem one_lt_pow {lt : G → G → Prop} [IsTrans G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) {g : G} (hg : lt 1 g) (k : ℕ) :
    lt 1 (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [pow_succ]
    exact cone_mul hl ih hg

/-- A group with a left-invariant strict total order has no torsion: an element with a trivial
positive power is trivial. -/
theorem eq_one_of_pow_eq_one {lt : G → G → Prop} [IsStrictTotalOrder G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) {g : G} {k : ℕ} (hk : k ≠ 0)
    (h : g ^ k = 1) : g = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hirr : ∀ a, ¬lt a a := fun a => Std.Irrefl.irrefl (r := lt) a
  rcases cone_trichotomy hl g with h1 | h1 | h1
  · exact h1.1
  · have h2 := one_lt_pow hl h1.2.1 m
    rw [h] at h2
    exact absurd h2 (hirr 1)
  · have h2 := one_lt_pow hl h1.2.2 m
    rw [inv_pow, h, inv_one] at h2
    exact absurd h2 (hirr 1)

/-- A left-invariant strict total order on a group gives a right-invariant one with the same
elements above `1`, for which `g` is below `h` when `h⁻¹` is below `g⁻¹` in the given order. -/
theorem exists_rightInvariant {lt : G → G → Prop} [IsStrictTotalOrder G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) :
    ∃ lt' : G → G → Prop, IsStrictTotalOrder G lt' ∧
      (∀ f g h : G, lt' g h → lt' (g * f) (h * f)) ∧ ∀ g : G, lt' 1 g ↔ lt 1 g := by
  refine ⟨fun g h => lt h⁻¹ g⁻¹, isStrictTotalOrder_of _ ?_ ?_ ?_, ?_, ?_⟩
  · exact fun a => Std.Irrefl.irrefl (r := lt) a⁻¹
  · exact fun a b c hab hbc => IsTrans.trans (r := lt) _ _ _ hbc hab
  · intro a b
    by_cases h1 : lt b⁻¹ a⁻¹
    · exact Or.inl h1
    · by_cases h2 : lt a⁻¹ b⁻¹
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (inv_injective
          (Std.Trichotomous.trichotomous (r := lt) _ _ h2 h1)))
  · intro f g h hgh
    rw [mul_inv_rev, mul_inv_rev]
    exact hl f⁻¹ _ _ hgh
  · intro g
    change lt g⁻¹ 1⁻¹ ↔ lt 1 g
    rw [inv_one]
    constructor
    · intro h
      have h1 := hl g _ _ h
      rwa [mul_inv_cancel, mul_one] at h1
    · intro h
      have h1 := hl g⁻¹ _ _ h
      rwa [mul_one, inv_mul_cancel] at h1

end CatLib.LeftInvariantOrder

/-!
# Constructions of positive cones

A positive cone of a group `G` is a subset `P` that is closed under products, does not contain
`1`, and contains `g` or `g⁻¹` for every `g ≠ 1`; it is the set of the elements above `1` for a
strict total order on `G` invariant under multiplication on the left. The three conditions are
written out as hypotheses, for a bare subset.

## Main definitions and results

* `LeftInvariantOrder.lexCone P r l`: the cone that compares first by a homomorphism `r` to the
  integers, then by a real-valued function `l` that is additive on the kernel of `r`, then by `P`.
* `LeftInvariantOrder.replaceCone P S Q`: the cone `P` with its part in the subgroup `S`
  replaced by a cone `Q` of `S`; it is a cone when `S` absorbs the elements of `P` outside it.
* `LeftInvariantOrder.not_countable_of_injective_cones`: a group with an injective family of
  positive cones indexed by the real numbers has uncountably many left-invariant strict total
  orders.
-/

namespace CatLib.LeftInvariantOrder

variable {G : Type*} [Group G]

/-- A subset that is closed under products, does not contain `1` and contains `g` or `g⁻¹` for
every `g ≠ 1` satisfies the trichotomy of `LeftInvariantOrder.exists_of_cone`. -/
theorem cone_trichotomy_of {P : Set G} (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) (hone : (1 : G) ∉ P)
    (htot : ∀ g : G, g ≠ 1 → g ∈ P ∨ g⁻¹ ∈ P) (g : G) :
    (g = 1 ∧ g ∉ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∈ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∉ P ∧ g⁻¹ ∈ P) := by
  by_cases hg : g = 1
  · subst hg
    exact Or.inl ⟨rfl, hone, by rwa [inv_one]⟩
  · have hboth : ¬(g ∈ P ∧ g⁻¹ ∈ P) := fun h => hone (by simpa using hmul g h.1 g⁻¹ h.2)
    rcases htot g hg with h | h
    · exact Or.inr (Or.inl ⟨hg, h, fun h' => hboth ⟨h, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨hg, fun h' => hboth ⟨h', h⟩, h⟩)

/-- The lexicographic cone of a homomorphism `r` to the integers, a real-valued function `l`
and a subset `P`: an element belongs to it when `r` is positive on it, or `r` is trivial and
`l` is positive on it, or `r` is trivial, `l` vanishes on it and it belongs to `P`. -/
def lexCone (P : Set G) (r : G →* Multiplicative ℤ) (l : G → ℝ) : Set G :=
  {g | 0 < Multiplicative.toAdd (r g) ∨ (r g = 1 ∧ 0 < l g) ∨ (r g = 1 ∧ l g = 0 ∧ g ∈ P)}

section lexCone

variable {P : Set G} {r : G →* Multiplicative ℤ} {l : G → ℝ}

/-- A function that is additive on the kernel of `r` vanishes at `1`. -/
private theorem l_one (hl : ∀ g h : G, r g = 1 → r h = 1 → l (g * h) = l g + l h) : l 1 = 0 := by
  have h := hl 1 1 (map_one r) (map_one r)
  rw [mul_one] at h
  linarith

/-- The lexicographic cone is closed under products, when `P` is and `l` is additive on the
kernel of `r`. -/
theorem lexCone_mul (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P)
    (hl : ∀ g h : G, r g = 1 → r h = 1 → l (g * h) = l g + l h) :
    ∀ a ∈ lexCone P r l, ∀ b ∈ lexCone P r l, a * b ∈ lexCone P r l := by
  intro a ha b hb
  have key : ∀ g ∈ lexCone P r l, 0 ≤ Multiplicative.toAdd (r g) := by
    rintro g (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h.le
    · simp [h]
    · simp [h]
  have hab : Multiplicative.toAdd (r (a * b)) =
      Multiplicative.toAdd (r a) + Multiplicative.toAdd (r b) := by
    rw [map_mul, toAdd_mul]
  rcases ha with ha1 | ha2
  · exact Or.inl (by have := key b hb; omega)
  · rcases hb with hb1 | hb2
    · exact Or.inl (by have := key a (Or.inr ha2); omega)
    · have hra : r a = 1 := ha2.elim (fun h => h.1) fun h => h.1
      have hrb : r b = 1 := hb2.elim (fun h => h.1) fun h => h.1
      have hrab : r (a * b) = 1 := by rw [map_mul, hra, hrb, mul_one]
      have hlab := hl a b hra hrb
      rcases ha2 with ⟨-, ha⟩ | ⟨-, ha, haP⟩ <;> rcases hb2 with ⟨-, hb⟩ | ⟨-, hb, hbP⟩
      · exact Or.inr (Or.inl ⟨hrab, by linarith⟩)
      · exact Or.inr (Or.inl ⟨hrab, by linarith⟩)
      · exact Or.inr (Or.inl ⟨hrab, by linarith⟩)
      · exact Or.inr (Or.inr ⟨hrab, by linarith, hmul a haP b hbP⟩)

/-- The lexicographic cone does not contain `1`, when `P` does not and `l` is additive on the
kernel of `r`. -/
theorem one_notMem_lexCone (hone : (1 : G) ∉ P)
    (hl : ∀ g h : G, r g = 1 → r h = 1 → l (g * h) = l g + l h) : (1 : G) ∉ lexCone P r l := by
  have h0 := l_one hl
  rintro (h | ⟨-, h⟩ | ⟨-, -, h⟩)
  · simp at h
  · linarith
  · exact hone h

/-- The lexicographic cone contains `g` or `g⁻¹` for every `g ≠ 1`, when `P` does and `l` is
additive on the kernel of `r`. -/
theorem lexCone_total (htot : ∀ g : G, g ≠ 1 → g ∈ P ∨ g⁻¹ ∈ P)
    (hl : ∀ g h : G, r g = 1 → r h = 1 → l (g * h) = l g + l h) :
    ∀ g : G, g ≠ 1 → g ∈ lexCone P r l ∨ g⁻¹ ∈ lexCone P r l := by
  intro g hg
  have h0 := l_one hl
  rcases lt_trichotomy (Multiplicative.toAdd (r g)) 0 with h | h | h
  · refine Or.inr (Or.inl ?_)
    rw [map_inv, toAdd_inv]
    omega
  · have hr : r g = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using h
    have hr' : r g⁻¹ = 1 := by rw [map_inv, hr, inv_one]
    have hinv : l g + l g⁻¹ = 0 := by
      rw [← hl g g⁻¹ hr hr', mul_inv_cancel, h0]
    rcases lt_trichotomy (l g) 0 with h1 | h1 | h1
    · exact Or.inr (Or.inr (Or.inl ⟨hr', by linarith⟩))
    · rcases htot g hg with h2 | h2
      · exact Or.inl (Or.inr (Or.inr ⟨hr, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hr', by linarith, h2⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hr, h1⟩))
  · exact Or.inl (Or.inl h)

end lexCone

/-- The subset obtained from `P` by replacing its part in the subgroup `S` by `Q`: the elements
of `P` outside `S`, together with the elements of `Q`. -/
def replaceCone (P : Set G) (S : Subgroup G) (Q : Set G) : Set G :=
  {g | (g ∈ P ∧ g ∉ S) ∨ g ∈ Q}

section replaceCone

variable {P Q : Set G} {S : Subgroup G}

/-- `replaceCone P S Q` is closed under products, when `P` and `Q` are, `P` does not contain
`1`, `Q` lies in `S`, and the products of an element of `P` outside `S` with the elements of `S`
stay in `P`. -/
theorem replaceCone_mul (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) (hone : (1 : G) ∉ P)
    (hS : ∀ g ∈ P, g ∉ S → ∀ s ∈ S, s * g ∈ P ∧ g * s ∈ P) (hQS : Q ⊆ ↑S)
    (hQmul : ∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q) :
    ∀ a ∈ replaceCone P S Q, ∀ b ∈ replaceCone P S Q, a * b ∈ replaceCone P S Q := by
  rintro a (⟨haP, haS⟩ | haQ) b (⟨hbP, hbS⟩ | hbQ)
  · refine Or.inl ⟨hmul a haP b hbP, fun hab => hone ?_⟩
    have h1 : (a * b)⁻¹ * a ∈ P := (hS a haP haS _ (S.inv_mem hab)).1
    have h2 := hmul _ h1 b hbP
    rwa [mul_assoc, inv_mul_cancel] at h2
  · refine Or.inl ⟨(hS a haP haS b (hQS hbQ)).2, fun hab => haS ?_⟩
    have h := S.mul_mem hab (S.inv_mem (hQS hbQ))
    rwa [mul_inv_cancel_right] at h
  · refine Or.inl ⟨(hS b hbP hbS a (hQS haQ)).1, fun hab => hbS ?_⟩
    have h := S.mul_mem (S.inv_mem (hQS haQ)) hab
    rwa [inv_mul_cancel_left] at h
  · exact Or.inr (hQmul a haQ b hbQ)

/-- `replaceCone P S Q` does not contain `1`, when `Q` does not. -/
theorem one_notMem_replaceCone (hQone : (1 : G) ∉ Q) : (1 : G) ∉ replaceCone P S Q := by
  rintro (⟨-, h⟩ | h)
  · exact h S.one_mem
  · exact hQone h

/-- `replaceCone P S Q` contains `g` or `g⁻¹` for every `g ≠ 1`, when `P` does and `Q` does for
the elements of `S`. -/
theorem replaceCone_total (htot : ∀ g : G, g ≠ 1 → g ∈ P ∨ g⁻¹ ∈ P)
    (hQtot : ∀ s ∈ S, s ≠ 1 → s ∈ Q ∨ s⁻¹ ∈ Q) :
    ∀ g : G, g ≠ 1 → g ∈ replaceCone P S Q ∨ g⁻¹ ∈ replaceCone P S Q := by
  intro g hg
  by_cases hgS : g ∈ S
  · exact (hQtot g hgS hg).imp Or.inr Or.inr
  · have hgS' : g⁻¹ ∉ S := fun h => hgS (by simpa using S.inv_mem h)
    exact (htot g hg).imp (fun h => Or.inl ⟨h, hgS⟩) fun h => Or.inl ⟨h, hgS'⟩

/-- The part of `replaceCone P S Q` in `S` is `Q`, when `Q` lies in `S`. -/
theorem replaceCone_inter (hQS : Q ⊆ ↑S) : replaceCone P S Q ∩ ↑S = Q := by
  ext g
  constructor
  · rintro ⟨⟨-, h⟩ | h, hgS⟩
    · exact absurd hgS h
    · exact h
  · exact fun h => ⟨Or.inr h, hQS h⟩

end replaceCone

/-- A group with an injective family of positive cones indexed by the real numbers has
uncountably many strict total orders invariant under multiplication on the left. -/
theorem not_countable_of_injective_cones (F : ℝ → Set G) (hF : Function.Injective F)
    (hmul : ∀ t, ∀ a ∈ F t, ∀ b ∈ F t, a * b ∈ F t) (hone : ∀ t, (1 : G) ∉ F t)
    (htot : ∀ t, ∀ g : G, g ≠ 1 → g ∈ F t ∨ g⁻¹ ∈ F t) :
    ¬Set.Countable {lt : G → G → Prop |
      IsStrictTotalOrder G lt ∧ ∀ f g h : G, lt g h → lt (f * g) (f * h)} := by
  intro hc
  let φ : ℝ → G → G → Prop := fun t g h => g⁻¹ * h ∈ F t
  have hmem : Set.MapsTo φ Set.univ {lt : G → G → Prop |
      IsStrictTotalOrder G lt ∧ ∀ f g h : G, lt g h → lt (f * g) (f * h)} := by
    intro t _
    obtain ⟨lt, h1, h2, h3⟩ := exists_of_cone (F t) (hmul t)
      (cone_trichotomy_of (hmul t) (hone t) (htot t))
    have hlt : lt = φ t := by
      funext g h
      exact propext (h3 g h)
    rw [← hlt]
    exact ⟨h1, h2⟩
  have hinj : Set.InjOn φ Set.univ := by
    intro t _ t' _ h
    apply hF
    ext g
    have h' := congrFun (congrFun h 1) g
    simp only [φ, inv_one, one_mul] at h'
    rw [h']
  exact Cardinal.not_countable_real (hmem.countable_of_injOn hinj hc)

end CatLib.LeftInvariantOrder
