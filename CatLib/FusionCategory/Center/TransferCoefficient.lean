/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:13:51 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferSlice
public import CatLib.FusionCategory.IsotypicBasis

/-! # Matrix coefficients from the composition pairing

On an object of the center the transfer acts on maps to the
tensor unit. Pairing against a map from the unit gives exactly the
closed crossing of Etingof, Nikshych and Ostrik, §3. Products of
these coefficients behave well under tensor products of central
objects. No dagger is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory Semisimple
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

local instance unitSimple : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ

def pair {V : C} (u : 𝟙_ C ⟶ V) : (V ⟶ 𝟙_ C) →ₗ[ℂ] ℂ :=
  (simplePairing ℂ (𝟙_ C) V).flip u

/-- Both halves of the unit multiplicity pairing are perfect. -/
def vectorEquiv (V : C) : (𝟙_ C ⟶ V) ≃ₗ[ℂ] Module.Dual ℂ (V ⟶ 𝟙_ C) :=
  (Module.evalEquiv ℂ _).trans (simplePairingEquiv ℂ (𝟙_ C) V).dualMap

theorem vectorEquiv_apply {V : C} (u : 𝟙_ C ⟶ V) : vectorEquiv V u = pair u := rfl

theorem pair_eq {V : C} (u : 𝟙_ C ⟶ V) (f : V ⟶ 𝟙_ C) :
    pair u f • 𝟙 (𝟙_ C) = u ≫ f :=
  simpleScalar_smul_id ℂ _

theorem pair_iff {V : C} (u : 𝟙_ C ⟶ V) (f : V ⟶ 𝟙_ C) {a : ℂ} :
    pair u f = a ↔ u ≫ f = a • 𝟙 (𝟙_ C) := by
  rw [← pair_eq]
  exact (smul_left_injective ℂ (id_nonzero (𝟙_ C))).eq_iff.symm

variable (p : PivotalStructure C)

def coefficient (Z : Center C) (u : 𝟙_ C ⟶ Z.1) (f : Z.1 ⟶ 𝟙_ C) (X : C) : ℂ :=
  pair u (transfer p X Z f)

theorem coefficient_slice (Z : Center C) (u : 𝟙_ C ⟶ Z.1) (f : Z.1 ⟶ 𝟙_ C)
    (X : C) {a : ℂ} (ha : crossingSlice Z X u f = a • 𝟙 X) :
    coefficient p Z u f X = a * pivotalDimension ℂ p X :=
  (pair_iff _ _).mpr (transfer_slice p Z X u f ha)

theorem coefficient_tensor (Z W : Center C) (u : 𝟙_ C ⟶ Z.1) (v : 𝟙_ C ⟶ W.1)
    (f : Z.1 ⟶ 𝟙_ C) (g : W.1 ⟶ 𝟙_ C) (X : C) [Simple X] :
    coefficient p (Z ⊗ W) (tensorVector u v) (tensorFunctional f g) X =
      coefficient p Z u f X * coefficient p W v g X / pivotalDimension ℂ p X := by
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id ℂ (crossingSlice Z X u f)
  obtain ⟨b,hb⟩ := endomorphism_simple_eq_smul_id ℂ (crossingSlice W X v g)
  have e : crossingSlice (Z ⊗ W) X (tensorVector u v) (tensorFunctional f g) = (b*a) • 𝟙 X := by
    rw [crossingSlice_tensor,← ha,← hb,Linear.smul_comp,id_comp,smul_smul]
  have n : pivotalDimension ℂ p X ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := X) (p.iso.app X)
  rw [coefficient_slice p _ _ _ _ e,coefficient_slice p _ _ _ _ ha.symm,
    coefficient_slice p _ _ _ _ hb.symm,eq_div_iff n]
  ring

variable [Fintype (SimpleClass C)]
local notation "U" => centralInductionObj ℂ (𝟙_ C)

def coefficientDual (Z : Center C) (u : 𝟙_ C ⟶ Z.1) : Module.Dual ℂ (Z ⟶ U) :=
  (pair u).comp (functionalEquiv Z).toLinearMap

theorem coefficient_action (Z : Center C) (u : 𝟙_ C ⟶ Z.1) (f : Z.1 ⟶ 𝟙_ C)
    (X : C) :
    coefficientDual Z u (InducedUnit.transferRepresentation p Z (GrothendieckRing.of X)
      ((functionalEquiv Z).symm f)) = coefficient p Z u f X := by
  rw [InducedUnit.transferRepresentation_of,coefficientDual,LinearMap.comp_apply,
    LinearEquiv.coe_coe, functionalEquiv_transfer,LinearEquiv.apply_symm_apply]
  rfl

end CatLib.FusionCenter
