/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Abelian
public import CatLib.TensorCategory.Pivotal.PivotalDimension

/-! # Scalar dimensions under the central forgetful functor -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
  [RigidCategory (Center C)] [IsFusionCategory k (Center C)]

/-- The scalar traces agree under the canonical identifications of both unit
endomorphism rings with the base field. -/
theorem centerDimension_eq_pivotalDimension_over (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (Z : Center C) :
    ribbonTrace k r Z (𝟙 Z) = pivotalDimension k p Z.1 := by
  let a := ribbonTrace k r Z (𝟙 Z)
  have hz := (TensorCategory.unitEndEquiv (k := k) (C := Center C)).apply_symm_apply (r.trace (𝟙 Z))
  change algebraMap k (End (𝟙_ (Center C))) a = r.trace (𝟙 Z) at hz
  rw [Algebra.algebraMap_eq_smul_one] at hz
  have h := (congrArg (fun z : End (𝟙_ (Center C)) => z.asHom.f) hz).trans
    (forget_center_dimension p r ht Z)
  change a • 𝟙 (𝟙_ C) = (p.dim Z.1).asHom at h
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).injective
  change _ = (TensorCategory.unitEndEquiv (k := k) (C := C))
    ((TensorCategory.unitEndEquiv (k := k) (C := C)).symm _)
  rw [AlgEquiv.apply_symm_apply]
  change (algebraMap k (End (𝟙_ C))) a = _
  rw [Algebra.algebraMap_eq_smul_one]
  exact End.ext h

end

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
  [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]

/-- The scalar traces agree under the canonical identifications of both unit
endomorphism rings with the base field. -/
theorem centerDimension_eq_pivotalDimension (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (Z : Center C) :
    ribbonTrace ℂ r Z (𝟙 Z) = pivotalDimension ℂ p Z.1 :=
  centerDimension_eq_pivotalDimension_over ℂ p r ht Z

end CatLib.FusionCenter
