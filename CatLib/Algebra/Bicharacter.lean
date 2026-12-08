/-
Adapted from PaperLib.CategoryTheory.Monoidal.TambaraYamagami (e40841e3).
Released under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import Mathlib.Algebra.Group.AddChar

/-! # Orthogonality of symmetric nondegenerate bicharacters -/

@[expose] public section

namespace CatLib

/-- A symmetric bicharacter `χ : A → A → kˣ` on an additive commutative group `A` with values in
the units of a commutative monoid `k`. -/
class IsSymmetricBicharacter {A k : Type*} [AddCommGroup A] [CommMonoid k]
    (χ : A → A → kˣ) : Prop where
  /-- Multiplicativity in the left argument. -/
  map_add_left : ∀ a₁ a₂ b, χ (a₁ + a₂) b = χ a₁ b * χ a₂ b
  /-- Multiplicativity in the right argument. -/
  map_add_right : ∀ a b₁ b₂, χ a (b₁ + b₂) = χ a b₁ * χ a b₂
  /-- Symmetry `χ a b = χ b a`. -/
  symm : ∀ a b, χ a b = χ b a

/-- A symmetric bicharacter `χ : A → A → kˣ` is non-degenerate if its radical vanishes. -/
class IsNondegenerateBicharacter {A k : Type*} [AddCommGroup A] [CommMonoid k]
    (χ : A → A → kˣ) : Prop extends IsSymmetricBicharacter χ where
  /-- Only `0 : A` pairs trivially with every element of `A`. -/
  eq_zero_of_forall_eq_one : ∀ a, (∀ b, χ a b = 1) → a = 0

section BicharacterLemmas

variable {A k : Type*} [AddCommGroup A] [CommMonoid k] {χ : A → A → kˣ}

@[simp, grind =] theorem isSymmetricBicharacter_iff :
    IsSymmetricBicharacter χ ↔
      (∀ a₁ a₂ b, χ (a₁ + a₂) b = χ a₁ b * χ a₂ b) ∧
        (∀ a b₁ b₂, χ a (b₁ + b₂) = χ a b₁ * χ a b₂) ∧ (∀ a b, χ a b = χ b a) :=
  ⟨fun h ↦ ⟨h.map_add_left, h.map_add_right, h.symm⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[simp, grind =] theorem isNondegenerateBicharacter_iff :
    IsNondegenerateBicharacter χ ↔
      IsSymmetricBicharacter χ ∧ ∀ a, (∀ b, χ a b = 1) → a = 0 :=
  ⟨fun h ↦ ⟨h.toIsSymmetricBicharacter, h.eq_zero_of_forall_eq_one⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsSymmetricBicharacter := h₁, eq_zero_of_forall_eq_one := h₂ }⟩

namespace IsSymmetricBicharacter

/-- A symmetric bicharacter evaluates to `1` at `0` in its left argument. -/
theorem map_zero_left [IsSymmetricBicharacter χ] (b : A) : χ 0 b = 1 :=
  mul_left_cancel (a := χ 0 b) <| by rw [← map_add_left (χ := χ) 0 0 b, zero_add, mul_one]

/-- A symmetric bicharacter evaluates to `1` at `0` in its right argument. -/
theorem map_zero_right [IsSymmetricBicharacter χ] (a : A) : χ a 0 = 1 := by
  rw [symm (χ := χ) a 0, map_zero_left (χ := χ)]

/-- A symmetric bicharacter inverts values under negation in its left argument. -/
theorem map_neg_left [IsSymmetricBicharacter χ] (a b : A) : χ (-a) b = (χ a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← map_add_left (χ := χ) (-a) a b, neg_add_cancel, map_zero_left (χ := χ)]

/-- A symmetric bicharacter inverts values under negation in its right argument. -/
theorem map_neg_right [IsSymmetricBicharacter χ] (a b : A) : χ a (-b) = (χ a b)⁻¹ := by
  rw [symm (χ := χ) a (-b), map_neg_left (χ := χ), symm (χ := χ) b a]

theorem map_sub_left [IsSymmetricBicharacter χ] (a₁ a₂ b : A) :
    χ (a₁ - a₂) b = χ a₁ b * (χ a₂ b)⁻¹ := by
  rw [sub_eq_add_neg, map_add_left (χ := χ), map_neg_left (χ := χ)]

theorem map_sub_right [IsSymmetricBicharacter χ] (a b₁ b₂ : A) :
    χ a (b₁ - b₂) = χ a b₁ * (χ a b₂)⁻¹ := by
  rw [sub_eq_add_neg, map_add_right (χ := χ), map_neg_right (χ := χ)]

end IsSymmetricBicharacter

theorem IsNondegenerateBicharacter.eq_zero_of_forall_eq_one_right
    [IsNondegenerateBicharacter χ] (b : A) (hb : ∀ a, χ a b = 1) : b = 0 :=
  IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ) b fun a ↦ by
    rw [IsSymmetricBicharacter.symm (χ := χ) b a, hb a]

end BicharacterLemmas

/-- Evaluation of the second variable as a Mathlib additive character. -/
def IsSymmetricBicharacter.character {A k : Type*} [AddCommGroup A] [CommMonoid k]
    (χ : A → A → kˣ) [IsSymmetricBicharacter χ] (a : A) : AddChar A k where
  toFun b := χ a b
  map_zero_eq_one' := by rw [IsSymmetricBicharacter.map_zero_right (χ := χ)]; rfl
  map_add_eq_mul' b c := by rw [IsSymmetricBicharacter.map_add_right (χ := χ)]; rfl

@[simp] theorem IsSymmetricBicharacter.character_apply {A k : Type*} [AddCommGroup A] [CommMonoid k]
    (χ : A → A → kˣ) [IsSymmetricBicharacter χ] (a b : A) : character χ a b = (χ a b : k) := rfl

@[simp] theorem IsNondegenerateBicharacter.character_eq_zero_iff {A k : Type*}
    [AddCommGroup A] [CommMonoid k] (χ : A → A → kˣ) [IsNondegenerateBicharacter χ] (a : A) :
    IsSymmetricBicharacter.character χ a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ)
    intro b
    exact Units.ext (DFunLike.congr_fun h b)
  · rintro rfl
    ext b
    change ((χ 0 b : kˣ) : k) = 1
    rw [IsSymmetricBicharacter.map_zero_left (χ := χ)]; rfl

section BicharacterOrthogonality

variable {A k : Type*} [AddCommGroup A] [Fintype A] [CommSemiring k] [IsDomain k] {χ : A → A → kˣ}

/-- Character sum orthogonality for a symmetric non-degenerate bicharacter over a commutative semiring without zero divisors. -/
theorem sum_bicharacter_eq_ite [DecidableEq A] [IsNondegenerateBicharacter χ] (a : A) :
    ∑ b : A, ((χ a b : kˣ) : k) = if a = 0 then (Fintype.card A : k) else 0 := by
  classical
  simpa only [IsNondegenerateBicharacter.character_eq_zero_iff, IsSymmetricBicharacter.character_apply] using
    (IsSymmetricBicharacter.character χ a).sum_eq_ite

/-- Left-summed character orthogonality `∑ b : A, χ b a = |A| * δ_{a, 0}`. -/
theorem sum_bicharacter_left_eq_ite [DecidableEq A] [IsNondegenerateBicharacter χ] (a : A) :
    ∑ b : A, ((χ b a : kˣ) : k) = if a = 0 then (Fintype.card A : k) else 0 := by
  simp_rw [IsSymmetricBicharacter.symm (χ := χ) _ a]
  exact sum_bicharacter_eq_ite a

end BicharacterOrthogonality

end CatLib
