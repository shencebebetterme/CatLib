/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:09:25 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Pivotal
public import CatLib.FusionCategory.Dimension.SlopeOrder
public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.TensorCategory.Ribbon.RibbonPivotal

/-! # The slope under a change of pivotal structure -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C)

omit [IsAlgClosed k] in
theorem pivotalDimension_modify (s : TensorIdentityAut C) (X : C) (z : k)
    (h : s.app X = z • 𝟙 X) :
    pivotalDimension k (p.modify s) X = z * pivotalDimension k p X := by
  change quantumDimension k (s.app X ≫ p.iso.hom.app X) = _
  rw [h, Linear.smul_comp, Category.id_comp]
  exact (quantumDimensionLinear k X).map_smul z (p.iso.hom.app X)

/-- Starting at a spherical pivot, changing it by a tensor automorphism
gives the inverse square of the automorphism as the new slope. -/
theorem pivotalSlopeAut_modify (hp : p.IsSpherical) (s : TensorIdentityAut C) :
    pivotalSlopeAut k (p.modify s) = (s ^ 2)⁻¹ := by
  apply TensorIdentityAut.ext
  intro X
  apply hom_ext_from_simple k
  intro i f
  rw [naturality, naturality, pivotalSlopeAut_app]
  let z : k := s.simpleScalar k i
  have hn : z ≠ 0 := Units.ne_zero _
  have h : s.app i.rep = z • 𝟙 i.rep := simpleScalar_spec k s i
  have hi : (s⁻¹).app i.rep = z⁻¹ • 𝟙 i.rep := by
    apply (cancel_epi (s.app i.rep)).mp
    rw [app_inv, h, Linear.smul_comp, Category.id_comp, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hd : s.app (i.repᘁ : C) = z⁻¹ • 𝟙 (i.repᘁ : C) := by
    have e : ((s⁻¹).app i.rep)ᘁ = s.app (i.repᘁ : C) :=
      RibbonStructure.mate_eq_inv_app (s⁻¹).val.asIso i.rep
    rw [← e, hi]
    have m : rightAdjointMate (z⁻¹ • 𝟙 i.rep) = z⁻¹ • rightAdjointMate (𝟙 i.rep) := by
      simp [rightAdjointMate]
    rw [m, rightAdjointMate_id]
  have hs : pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hp i.rep).symm
  have nz : pivotalDimension k p i.rep ≠ 0 :=
    simple_quantumDimension_ne_zero k (X := i.rep) (p.iso.app i.rep)
  rw [pivotalSlope, pivotalDimension_modify p s _ _ hd, pivotalDimension_modify p s _ _ h,
    hs, ← inv_pow, sq, mul_app, hi, mul_div_mul_right _ _ nz, div_eq_mul_inv]
  simp only [Linear.smul_comp, Category.id_comp, smul_smul]

end CatLib
