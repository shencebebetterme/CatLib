/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:17:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BraidedTensorProduct
public import Mathlib.CategoryTheory.Preadditive.SingleObj

/-! # The one-object tensor category of a commutative algebra

To extend scalars of a K-linear category to L, tensor with the
one-object category with endomorphism algebra L. The tensor product,
duals and braiding then come directly from the linear tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- Extension of scalars on Hom spaces, before any idempotent completion. -/
abbrev ScalarExtension (K L C : Type*) := LinearTensorProduct K (CategoryTheory.SingleObj L) C

namespace ScalarExtension
open CategoryTheory MonoidalCategory
variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]

scoped instance : Linear K (SingleObj L) where
  homModule _ _ := inferInstanceAs (Module K L)
  smul_comp _ _ _ r f g := mul_smul_comm r g f
  comp_smul _ _ _ f r g := smul_mul_assoc r g f

scoped instance : MonoidalCategoryStruct (SingleObj L) where
  tensorObj _ _ := SingleObj.star L
  tensorHom f g := f * g
  whiskerLeft _ _ _ g := g
  whiskerRight f _ := f
  tensorUnit := SingleObj.star L
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

scoped instance : MonoidalCategory (SingleObj L) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun _ _ => one_mul (1 : L))
  (id_tensorHom := fun _ _ _ f => one_mul f)
  (tensorHom_id := fun f _ => mul_one f)
  (tensorHom_comp_tensorHom := fun a b c d => show (c * d) * (a * b) = (c * a) * (d * b) from
    mul_mul_mul_comm c d a b)
  (associator_naturality := fun a b c => show 1 * (a * b * c) = a * (b * c) * 1 by
    rw [one_mul,mul_one,mul_assoc])
  (leftUnitor_naturality := fun f => show 1 * (1 * f) = f * 1 by rw [one_mul,one_mul,mul_one])
  (rightUnitor_naturality := fun f => show 1 * (f * 1) = f * 1 by rw [one_mul])
  (pentagon := fun _ _ _ _ => by
    change (1 * (1 : L)) * 1 * (1 * 1) = 1 * 1
    simp)
  (triangle := fun _ _ => by
    change (1 * (1 : L)) * 1 = 1 * 1
    simp)

scoped instance : MonoidalPreadditive (SingleObj L) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

scoped instance : MonoidalLinear K (SingleObj L) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

scoped instance : BraidedCategory (SingleObj L) where
  braiding _ _ := Iso.refl _
  braiding_naturality_left f _ := (one_mul f).trans (mul_one f).symm
  braiding_naturality_right _ _ _ f := (one_mul f).trans (mul_one f).symm
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

@[instance_reducible] def pairing (X : SingleObj L) : ExactPairing X X where
  coevaluation' := 1
  evaluation' := 1
  coevaluation_evaluation' := by
    change (1 * (1 : L)) * 1 = 1 * 1
    simp
  evaluation_coevaluation' := by
    change (1 * (1 : L)) * 1 = 1 * 1
    simp

scoped instance : RigidCategory (SingleObj L) where
  rightDual X := { rightDual := X, exact := pairing X }
  leftDual X := { leftDual := X, exact := pairing X }

end ScalarExtension
end CatLib
