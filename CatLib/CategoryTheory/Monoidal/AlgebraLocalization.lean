/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:51:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EndLocalization
public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Inverting a point in an internal commutative algebra

For a point `z : 𝟙 ⟶ R`, stage `n` represents fractions with denominator
`zⁿ`. Symmetry and associativity make multiplication well defined on the
colimit, and the inclusion of stage zero is an algebra homomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.EndLocalization
open CategoryTheory MonoidalCategory MonoidalClosed Limits
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] {R : C} [MonObj R]
    (z : 𝟙_ C ⟶ R)

/-- Left multiplication by a point. -/
def times : End R := End.of ((λ_ R).inv ≫ z ▷ R ≫ μ[R])

@[reassoc] theorem times_left : (times z).asHom ▷ R ≫ μ[R] = μ[R] ≫ (times z).asHom := by
  change ((λ_ R).inv ≫ z ▷ R ≫ μ[R]) ▷ R ≫ μ[R] =
    μ[R] ≫ (λ_ R).inv ≫ z ▷ R ≫ μ[R]
  simp only [comp_whiskerRight, Category.assoc]
  rw [MonObj.mul_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
  monoidal

@[reassoc] theorem times_apply {X : C} (f : X ⟶ R) :
    f ≫ (times z).asHom = (λ_ X).inv ≫ (z ⊗ₘ f) ≫ μ[R] := by
  change f ≫ (λ_ R).inv ≫ z ▷ R ≫ μ[R] = _
  rw [leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc]

@[reassoc] theorem one_times : η[R] ≫ (times z).asHom = z := by
  rw [times_apply, MonObj.mul_one_hom, ← unitors_equal, Iso.inv_hom_id_assoc]

variable [BraidedCategory C] [IsCommMonObj R]

@[reassoc] theorem times_right : R ◁ (times z).asHom ≫ μ[R] = μ[R] ≫ (times z).asHom := by
  calc
    _ = R ◁ (times z).asHom ≫ (β_ R R).hom ≫ μ[R] := by rw [IsCommMonObj.mul_comm]
    _ = _ := by rw [BraidedCategory.braiding_naturality_right_assoc, times_left,
      IsCommMonObj.mul_comm_assoc]

variable [MonoidalClosed C] [HasColimitsOfShape ℕ C]
local notation "T" => times z
local notation "L" => obj (times z)
local notation "j" => stage (times z)

omit [IsCommMonObj R] in
theorem triple_ext {Y : C} {f g : ((L) ⊗ (L)) ⊗ (L) ⟶ Y}
    (h : ∀ i l n, (((j) i ⊗ₘ (j) l) ⊗ₘ (j) n) ≫ f =
      (((j) i ⊗ₘ (j) l) ⊗ₘ (j) n) ≫ g) : f = g := by
  apply left_ext (T)
  intro n
  apply (cancel_epi (β_ R ((L) ⊗ (L))).hom).mp
  apply curry_injective
  apply tensor_ext (T)
  intro i l
  rw [← curry_natural_left, ← curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← Category.assoc _ _ f, ← Category.assoc _ _ g, ← tensorHom_def, h]

theorem exists_mul :
    ∃ m : (L) ⊗ (L) ⟶ (L), ∀ i n, ((j) i ⊗ₘ (j) n) ≫ m = μ[R] ≫ (j) (i+n) := by
  apply tensor_descend (T) (fun i n => μ[R] ≫ (j) (i+n))
  · intro i n
    rw [times_left_assoc, Nat.succ_add, step]
  · intro i n
    rw [times_right_assoc, Nat.add_succ, step]

/-- Multiplication of fractions adds their denominator exponents. -/
def mul := (exists_mul z).choose

@[reassoc] theorem stage_mul (i n : ℕ) :
    ((j) i ⊗ₘ (j) n) ≫ mul z = μ[R] ≫ (j) (i+n) := (exists_mul z).choose_spec i n

@[instance_reducible] def algebra : MonObj (L) where
  one := η[R] ≫ (j) 0
  mul := mul z
  one_mul := by
    apply left_ext (T)
    intro i
    rw [← Category.assoc, ← tensorHom_def', leftUnitor_naturality,
      ← Category.id_comp ((j) i), ← tensorHom_comp_tensorHom_assoc, stage_mul,
      tensorHom_id, MonObj.one_mul_assoc, Nat.zero_add, Category.id_comp]
  mul_one := by
    apply right_ext (T)
    intro i
    rw [← Category.assoc, ← tensorHom_def, rightUnitor_naturality,
      ← Category.id_comp ((j) i), ← tensorHom_comp_tensorHom_assoc, stage_mul,
      id_tensorHom, MonObj.mul_one_assoc, Nat.add_zero, Category.id_comp]
  mul_assoc := by
    apply triple_ext z
    intro i l n
    rw [associator_naturality_assoc, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.comp_id, stage_mul, stage_mul,
      ← Category.id_comp ((j) n), ← Category.id_comp ((j) i),
      ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
      stage_mul, stage_mul, tensorHom_id, id_tensorHom, MonObj.mul_assoc_assoc, Nat.add_assoc]

attribute [local instance] algebra

theorem commutative : IsCommMonObj (L) where
  mul_comm := by
    apply tensor_ext (T)
    intro i n
    change _ ≫ (β_ _ _).hom ≫ mul z = _ ≫ mul z
    rw [BraidedCategory.braiding_naturality_assoc, stage_mul, stage_mul,
      IsCommMonObj.mul_comm_assoc, Nat.add_comm]

theorem isMonHom : IsMonHom ((j) 0) where
  one_hom := rfl
  mul_hom := (stage_mul z 0 0).symm

end CatLib.EndLocalization
