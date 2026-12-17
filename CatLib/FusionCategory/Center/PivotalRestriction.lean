/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:32:36 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PivotalSlope
public import CatLib.FusionCategory.Dimension.PivotalSide

/-! # The two pivotal dimensions under central restriction

A tensor automorphism of the identity acts by a single scalar on the
underlying object of a central simple. Applied to the slope, this allows
one to change the side of the pivotal trace throughout an induction sum.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- The component of `s` on the carrier of `Z` commutes with every half-braiding
of `Z`, so it defines an endomorphism in the center. -/
def TensorIdentityAut.centralEnd {C : Type*} [Category* C] [MonoidalCategory C]
    (s : TensorIdentityAut C) (Z : Center C) : Z ⟶ Z where
  f := s.app Z.1
  comm U := by
    have h := s.naturality (Z.2.β U).hom
    rw [s.app_tensor, s.app_tensor, tensorHom_def' (s.app U), tensorHom_def,
      Category.assoc, Z.2.naturality, ← Category.assoc, ← Category.assoc] at h
    exact (cancel_mono (s.app U ▷ Z.1)).mp h.symm

namespace FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- A central simple is homogeneous for every tensor automorphism `s` of the
identity. Each simple `i` in its restriction determines the scalar on the whole carrier. -/
theorem tensorAut_on_restriction (s : TensorIdentityAut C) (Z : Center C) [Simple Z]
    (i : SimpleClass C) {f : i.rep ⟶ Z.1} (hf : f ≠ 0) :
    s.app Z.1 = (s.simpleScalar k i : k) • 𝟙 Z.1 := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (s.centralEnd Z)
  have e : s.app Z.1 = c • 𝟙 Z.1 := congrArg Center.Hom.f hc.symm
  have h := s.naturality f
  rw [e, s.simpleScalar_spec k i, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at h
  rw [e, smul_left_injective k hf h]

/-- For `i` occurring in the restriction of a central simple `Z`, one has
`d(U(Z)ᘁ) = s(i) * d(U(Z))`, with `s(i) = d(iᘁ) / d(i)`. -/
theorem pivotalDimension_dual_restriction (p : PivotalStructure C)
    (Z : Center C) [Simple Z] (i : SimpleClass C) {f : i.rep ⟶ Z.1} (hf : f ≠ 0) :
    pivotalDimension k p (Z.1ᘁ : C) = pivotalSlope k p i * pivotalDimension k p Z.1 := by
  rw [← pivotalSlopeAut_trace, tensorAut_on_restriction k (pivotalSlopeAut k p) Z i hf,
    pivotalSlopeAut_scalar, Linear.smul_comp, Category.id_comp]
  exact (quantumDimensionLinear k Z.1).map_smul _ _

end FusionCenter
end CatLib
