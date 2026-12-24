/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:29:30 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.CenterMetric
public import CatLib.FusionCategory.Center.TransferSlice

/-! # The Hermitian pairing on the central multiplicity space

The inverse crossing is the adjoint crossing for a unitary central
object. Sliding a cup then proves the star identity on matrix coefficients.
See Etingof, Nikshych and Ostrik, §§3–4.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory FusionCenter
open CStarCategory UnitaryMonoidalCategory
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

def functionalInner {X : C} (f : X ⟶ 𝟙_ C) : (X ⟶ 𝟙_ C) →ₗ[ℂ] ℂ :=
  (TensorCategory.unitEndEquiv C ℂ).symm.toLinearMap ∘ₗ
    (End.linearEquiv (X := 𝟙_ C) (R := ℂ)).symm.toLinearMap ∘ₗ
    Linear.leftComp ℂ (𝟙_ C) (dagger f)

section
variable {X : C} (f g : X ⟶ 𝟙_ C)

theorem functionalInner_eq : dagger f ≫ g = functionalInner f g • 𝟙 (𝟙_ C) :=
  congrArg End.asHom ((TensorCategory.unitEndEquiv C ℂ).apply_symm_apply
    (End.of (dagger f ≫ g))).symm

theorem functionalInner_iff {a : ℂ} :
    functionalInner f g = a ↔ dagger f ≫ g = a • 𝟙 (𝟙_ C) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  rw [functionalInner_eq]
  exact (smul_left_injective ℂ (id_nonzero (𝟙_ C))).eq_iff.symm

theorem functionalInner_star : star (functionalInner f g) = functionalInner g f := by
  symm
  apply (functionalInner_iff _ _).mpr
  have k := congrArg dagger (functionalInner_eq f g)
  rwa [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,dagger_smul,
    DaggerCategory.dagger_id] at k

theorem functionalInner_nonneg : 0 ≤ functionalInner f f := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  obtain ⟨a,ha,e⟩ := simple_square (dagger f)
  rw [DaggerCategory.dagger_dagger] at e
  rw [(functionalInner_iff _ _).mpr e]
  exact Complex.zero_le_real.mpr ha

theorem functionalInner_definite (h : functionalInner f f = 0) : f = 0 := by
  apply (dagger_comp_eq_zero_iff _).mp
  rw [functionalInner_eq,h,zero_smul]
end

variable (p : PivotalStructure C)

theorem inner_transfer_slice (Z : Center C) (X : C) (f g : Z.1 ⟶ 𝟙_ C)
    {a : ℂ} (h : crossingSlice Z X (dagger f) g = a • 𝟙 X) :
    functionalInner f (transfer p X Z g) = a * pivotalDimension ℂ p X :=
  (functionalInner_iff _ _).mpr (transfer_slice p Z X (dagger f) g h)

theorem dagger_slice {Z : Center C} (hz : IsUnitaryCenter Z) (X : C)
    (f g : Z.1 ⟶ 𝟙_ C) :
    dagger (crossingSlice Z X (dagger f) g) = inverseSlice Z X (dagger g) f := by
  simp only [crossingSlice,inverseSlice,DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,
    dagger_whiskerRight,dagger_whiskerLeft,show dagger (λ_ X).inv = _ from
      (leftUnitor_unitary X).symm,show dagger (ρ_ X).hom = _ from rightUnitor_unitary X,
    show dagger (Z.2.β X).hom = _ from hz X,assoc]
  rfl

/-- The two dual simple strands have complex-conjugate coefficients. -/
theorem dual_slice {Z : Center C} (hz : IsUnitaryCenter Z) (X : C) [Simple X]
    (f g : Z.1 ⟶ 𝟙_ C) {a : ℂ} (h : crossingSlice Z X (dagger f) g = a • 𝟙 X) :
    crossingSlice Z (Xᘁ : C) (dagger g) f = star a • 𝟙 (Xᘁ : C) := by
  let := simple_rightDual ℂ X
  obtain ⟨b,hb⟩ := endomorphism_simple_eq_smul_id ℂ (crossingSlice Z (Xᘁ : C) (dagger g) f)
  have s := crossingSlice_slide Z X (dagger f) g
  rw [h,← dagger_slice hz,← hb,dagger_smul,DaggerCategory.dagger_id,
    MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight,whiskerLeft_id,Linear.comp_smul,Linear.comp_smul,comp_id] at s
  have t := smul_left_injective ℂ (exactPairing_maps_ne_zero X (Xᘁ : C) (id_nonzero X)).1 s
  rw [← hb,t,star_star]

theorem transfer_adjoint {Z : Center C} (hz : IsUnitaryCenter Z) (X : C) [Simple X]
    {d : ℝ} (h : pivotalDimension ℂ p X = (d : ℂ))
    (k : pivotalDimension ℂ p (Xᘁ : C) = (d : ℂ)) (f g : Z.1 ⟶ 𝟙_ C) :
    functionalInner f (transfer p (Xᘁ : C) Z g) =
      functionalInner (transfer p X Z f) g := by
  obtain ⟨a,e⟩ := endomorphism_simple_eq_smul_id ℂ (crossingSlice Z X (dagger g) f)
  rw [inner_transfer_slice p _ _ _ _ (dual_slice hz X g f e.symm),
    ← functionalInner_star g (transfer p X Z f),
    inner_transfer_slice p _ _ _ _ e.symm,h,k,star_mul',Complex.star_def,Complex.conj_ofReal]

/-- Tensor products of central objects realise the dimension-normalised
pointwise product of matrix coefficients on each simple. -/
theorem transfer_cross_coefficient (Z W : Center C) (X : C) [Simple X]
    (hn : pivotalDimension ℂ p X ≠ 0)
    (f g : Z.1 ⟶ 𝟙_ C) (v w : W.1 ⟶ 𝟙_ C) :
    functionalInner (tensorFunctional f v) (transfer p X (Z ⊗ W) (tensorFunctional g w)) =
      functionalInner f (transfer p X Z g) * functionalInner v (transfer p X W w) /
        pivotalDimension ℂ p X := by
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id ℂ (crossingSlice Z X (dagger f) g)
  obtain ⟨b,hb⟩ := endomorphism_simple_eq_smul_id ℂ (crossingSlice W X (dagger v) w)
  have eq : dagger (tensorFunctional f v) = tensorVector (dagger f) (dagger v) := by
    rw [tensorFunctional,DaggerCategory.dagger_comp,tensor_dagger,leftUnitor_unitary]
    rfl
  have h : crossingSlice (Z ⊗ W) X (dagger (tensorFunctional f v)) (tensorFunctional g w) =
      (b * a) • 𝟙 X := by
    rw [eq,crossingSlice_tensor,← ha,← hb,Linear.smul_comp,id_comp,smul_smul]
  erw [inner_transfer_slice p _ _ _ _ h,inner_transfer_slice p _ _ _ _ ha.symm,
    inner_transfer_slice p _ _ _ _ hb.symm,eq_div_iff hn]
  ring

theorem transfer_coefficient_tensor (Z W : Center C) (X : C) [Simple X]
    (hn : pivotalDimension ℂ p X ≠ 0) (f : Z.1 ⟶ 𝟙_ C) (g : W.1 ⟶ 𝟙_ C) :
    functionalInner (tensorFunctional f g) (transfer p X (Z ⊗ W) (tensorFunctional f g)) =
      functionalInner f (transfer p X Z f) * functionalInner g (transfer p X W g) /
        pivotalDimension ℂ p X :=
  transfer_cross_coefficient p Z W X hn f f g g

end CatLib.Unitary
