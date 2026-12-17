/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:07:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SubquotientImage
public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import CatLib.TensorCategory.Exactness.TensorImages
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # The tensor structure on the subquotient image (EGNO §6.3)

The image of a strong monoidal functor is closed under tensor products by
exactness of each tensor factor in the target. Duality reverses subobjects
and quotients, so it preserves this image as well. The resulting full
subcategory inherits the chosen tensor products and duals of the target.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- A full monoidal subcategory closed under the two ambient duals
inherits exact pairings by full faithfulness of its inclusion. -/
@[instance_reducible] def IsTensorSubcategory.rigidCategory {D : Type*} [Category* D]
    [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D] [RigidCategory D]
    {P : ObjectProperty D} [P.IsMonoidal] (h : IsTensorSubcategory P) :
    RigidCategory P.FullSubcategory where
  rightDual X := {
    rightDual := ⟨X.objᘁ, (h.dual X.property).2⟩
    exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ P.ι _ _ _
      X ⟨X.objᘁ, (h.dual X.property).2⟩ (RightRigidCategory.rightDual X.obj).exact }
  leftDual X := {
    leftDual := ⟨ᘁX.obj, (h.dual X.property).1⟩
    exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ P.ι _ _ _
      ⟨ᘁX.obj, (h.dual X.property).1⟩ X (LeftRigidCategory.leftDual X.obj).exact }

namespace subquotientImage
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MultiringCategory k D] (F : C ⥤ D) [F.Monoidal]
local notation "P" => subquotientImage F

include k in
/-- Subquotients of functor values are closed under tensor products. -/
theorem isMonoidal : (P).IsMonoidal where
  prop_unit := ⟨𝟙_ C, _, (Functor.Monoidal.εIso F).hom, 𝟙 _, inferInstance, inferInstance⟩
  prop_tensor := by
    rintro X Y ⟨A, S, i, p, mi, ep⟩ ⟨B, T, j, q, mj, eq⟩
    have := MultiringCategory.mono_tensorHom k i j
    exact ⟨A ⊗ B, S ⊗ T, (i ⊗ₘ j) ≫ (Functor.Monoidal.μIso F A B).hom, p ⊗ₘ q,
      inferInstance, MultiringCategory.epi_tensorHom k p q⟩

variable [RigidCategory C] [RigidCategory D]

include k in
/-- Taking mates reverses a subquotient presentation. The dual of a
functor value is again a value up to the canonical duality isomorphism. -/
theorem dual_mem {X : D} (h : (P) X) : (P) (ᘁX) ∧ (P) Xᘁ := by
  obtain ⟨A, S, i, p, mi, ep⟩ := h
  have hi : (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_cokernel i }
  have hp : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  constructor
  · have : Mono (ᘁp) := (leftDual_shortExact k _ hp).mono_f
    have : Epi (ᘁi) := (leftDual_shortExact k _ hi).epi_g
    let e := leftDualIso (mapExactPairing F (ᘁA) A) (HasLeftDual.exact (Y := F.obj A))
    exact (P).prop_of_mono (ᘁp) ((P).prop_of_epi (e.hom ≫ ᘁi) (obj F (ᘁA)).property)
  · have : Mono (pᘁ) := (rightDual_shortExact k _ hp).mono_f
    have : Epi (iᘁ) := (rightDual_shortExact k _ hi).epi_g
    let e := rightDualIso (mapExactPairing F A (Aᘁ)) (HasRightDual.exact (X := F.obj A))
    exact (P).prop_of_mono (pᘁ) ((P).prop_of_epi (e.hom ≫ iᘁ) (obj F (Aᘁ)).property)

variable [Abelian C] [F.Additive]

include k in
/-- The canonical subquotient image is a tensor subcategory in the sense of EGNO 4.11.1. -/
theorem isTensorSubcategory : IsTensorSubcategory (P) where
  unit := (isMonoidal k F).prop_unit
  sum V h := (P).prop_of_mono (biproduct.isoProduct V).hom ((P).prop_product h)
  subquotient := by
    rintro X Y ⟨S, i, p, mi, ep⟩ h
    exact (P).prop_of_epi p ((P).prop_of_mono i h)
  tensor := (isMonoidal k F).prop_tensor _ _
  dual := dual_mem k F

end subquotientImage
end CatLib
