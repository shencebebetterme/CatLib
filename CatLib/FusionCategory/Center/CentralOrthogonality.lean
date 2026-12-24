/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:22:46 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.SphericalOrthogonality
public import CatLib.FusionCategory.Center.TransferSupport
public import CatLib.FusionCategory.Center.TransferCoefficient

/-! # Spherical central characters

Etingof, Nikshych and Ostrik, Theorem 3.2 and Corollary 3.3.
We use the action on maps to the unit, so that a vector applied to
a translated functional is the trace of the closed crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory Semisimple InducedUnit
open scoped Classical ComplexOrder
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
variable (p : PivotalStructure C) (hs : p.IsSpherical)

theorem coefficient_trace (Z : Center C) (u : 𝟙_ C ⟶ Z.1) (f : Z.1 ⟶ 𝟙_ C)
    (X : C) [Simple X] :
    coefficient p Z u f X = quantumDimension ℂ (crossingSlice Z X u f ≫ p.iso.hom.app X) := by
  obtain ⟨a,e⟩ := endomorphism_simple_eq_smul_id ℂ (crossingSlice Z X u f)
  rw [coefficient_slice p _ _ _ _ e.symm,← e,Linear.smul_comp,id_comp]
  exact (map_smul (quantumDimensionLinear ℂ X) a (p.iso.hom.app X)).symm

variable [Fintype (SimpleClass C)]
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "G" => (∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

theorem transfer_nontrivial (Z : Center C) [Nontrivial (𝟙_ C ⟶ Z.1)] :
    Nontrivial (Z ⟶ U) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let e := (functionalEquiv Z).trans (simplePairingEquiv ℂ (𝟙_ C) Z.1)
  exact e.symm.injective.nontrivial

include hs

theorem central_dimension_positive (Z : Center C) [Simple Z] [Nontrivial (𝟙_ C ⟶ Z.1)] :
    0 < pivotalDimension ℂ p Z.1 := by
  let := transfer_nontrivial Z
  have h := representationCodegree_positive _ (transfer_irreducible p Z)
  rw [transfer_codegree p hs,centralSchurValue] at h
  have hG := sphericalGlobalDimension_positive p hs
  have s := complex_div_positive hG h
  rwa [div_div_eq_mul_div,mul_div_cancel_left₀ _ hG.ne'] at s

theorem coefficient_orthogonality (Z : Center C) [Simple Z] [Nontrivial (𝟙_ C ⟶ Z.1)]
    (u v : 𝟙_ C ⟶ Z.1) (f g : Z.1 ⟶ 𝟙_ C) :
    ∑ i : SimpleClass C, coefficient p Z u f i.rep *
        coefficient p Z v g (fusionDualClass ℂ i).rep =
      G / pivotalDimension ℂ p Z.1 * pair v f * pair u g := by
  let := transfer_nontrivial Z
  have h := representation_orthogonality _ (transfer_irreducible p Z)
    ((functionalEquiv Z).symm f) ((functionalEquiv Z).symm g) (coefficientDual Z u)
    (coefficientDual Z v)
  simp only [coefficient_action,transfer_codegree p hs,centralSchurValue] at h
  simpa only [coefficientDual,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h

end CatLib.FusionCenter
