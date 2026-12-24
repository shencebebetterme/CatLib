/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:28:18 +08:00
-/
module

public import CatLib.FusionCategory.Center.CentralAverage
public import CatLib.FusionCategory.Indicators.MonodromyTracePairing

/-! # Matrix coefficients of the central transfer

A vector and a functional turn a crossing on a simple strand into a
scalar times the identity. The transfer coefficient is this scalar
times the dimension of the strand. Juxtaposing two crossings multiplies
the unclosed coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

section
variable {C : Type*} [Category* C] [MonoidalCategory C]

def crossingSlice (Z : Center C) (X : C) (v : 𝟙_ C ⟶ Z.1) (f : Z.1 ⟶ 𝟙_ C) : X ⟶ X :=
  (λ_ X).inv ≫ v ▷ X ≫ (Z.2.β X).hom ≫ X ◁ f ≫ (ρ_ X).hom

def inverseSlice (Z : Center C) (X : C) (v : 𝟙_ C ⟶ Z.1) (f : Z.1 ⟶ 𝟙_ C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ v ≫ (Z.2.β X).inv ≫ f ▷ X ≫ (λ_ X).hom

def tensorFunctional {V W : C} (f : V ⟶ 𝟙_ C) (g : W ⟶ 𝟙_ C) : V ⊗ W ⟶ 𝟙_ C :=
  (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom

def tensorVector {V W : C} (u : 𝟙_ C ⟶ V) (v : 𝟙_ C ⟶ W) : 𝟙_ C ⟶ V ⊗ W :=
  (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v)

theorem crossingSlice_tensor (Z W : Center C) (X : C) (u : 𝟙_ C ⟶ Z.1)
    (v : 𝟙_ C ⟶ W.1) (f : Z.1 ⟶ 𝟙_ C) (g : W.1 ⟶ 𝟙_ C) :
    crossingSlice (Z ⊗ W) X (tensorVector u v) (tensorFunctional f g) =
      crossingSlice W X v g ≫ crossingSlice Z X u f := by
  simp only [crossingSlice,tensorVector,tensorFunctional,Center.tensor_β,Iso.trans_hom,
    Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,Center.tensor_fst]
  rw [tensorHom_def' u v,tensorHom_def' f g]
  calc
    _ = 𝟙 X ⊗≫ v ▷ X ⊗≫
        (u ▷ (W.1 ⊗ X) ≫ Z.1 ◁ (W.2.β X).hom) ⊗≫
        ((Z.2.β X).hom ▷ W.1 ≫ (X ⊗ Z.1) ◁ g) ⊗≫ X ◁ f ⊗≫ 𝟙 X := by monoidal
    _ = 𝟙 X ⊗≫ v ▷ X ⊗≫ (W.2.β X).hom ⊗≫
        (u ▷ (X ⊗ W.1) ≫ Z.1 ◁ (X ◁ g)) ⊗≫ (Z.2.β X).hom ⊗≫ X ◁ f ⊗≫ 𝟙 X := by
      rw [← whisker_exchange,← whisker_exchange (Z.2.β X).hom g]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem crossingSlice_slide [RigidCategory C] (Z : Center C) (X : C) (v : 𝟙_ C ⟶ Z.1)
    (f : Z.1 ⟶ 𝟙_ C) :
    η_ X (Xᘁ) ≫ crossingSlice Z X v f ▷ (Xᘁ : C) =
      η_ X (Xᘁ) ≫ X ◁ inverseSlice Z (Xᘁ : C) v f := by
  let D := (Xᘁ : C)
  let u := η_ X D
  let s (a : Z.1 ⟶ X ⊗ (Z.1 ⊗ D)) := v ≫ a ≫ X ◁ (f ▷ D ≫ (λ_ D).hom)
  dsimp only [crossingSlice,inverseSlice]
  calc
    _ = 𝟙 (𝟙_ C) ⊗≫ ((𝟙_ C) ◁ u ≫ v ▷ (X ⊗ D)) ⊗≫
        (Z.2.β X).hom ▷ D ⊗≫ X ◁ (f ▷ D) ⊗≫ 𝟙 _ := by dsimp only [u,D]; monoidal
    _ = s (𝟙 Z.1 ⊗≫ Z.1 ◁ u ⊗≫ (Z.2.β X).hom ▷ D ⊗≫ 𝟙 (X ⊗ (Z.1 ⊗ D))) := by
      rw [whisker_exchange]; dsimp only [s]; monoidal
    _ = s (𝟙 Z.1 ⊗≫ u ▷ Z.1 ⊗≫ X ◁ (Z.2.β D).inv ⊗≫ 𝟙 (X ⊗ (Z.1 ⊗ D))) :=
      congrArg s (halfBraiding_coevaluation_slide Z X)
    _ = 𝟙 (𝟙_ C) ⊗≫ ((𝟙_ C) ◁ v ≫ u ▷ Z.1) ⊗≫
        X ◁ ((Z.2.β D).inv ≫ f ▷ D) ⊗≫ 𝟙 _ := by dsimp only [s]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [u,D]; monoidal

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem transfer_slice (p : PivotalStructure C) (Z : Center C) (X : C) (v : 𝟙_ C ⟶ Z.1)
    (f : Z.1 ⟶ 𝟙_ C) {a : ℂ} (ha : crossingSlice Z X v f = a • 𝟙 X) :
    v ≫ transfer p X Z f = (a * pivotalDimension ℂ p X) • 𝟙 (𝟙_ C) := by
  have eq : v ▷ X ≫ (Z.2.β X).hom ≫ X ◁ f ≫ (ρ_ X).hom = a • (λ_ X).hom := by
    simpa [crossingSlice,Linear.comp_smul] using congrArg ((λ_ X).hom ≫ ·) ha
  have tr : η_ X (Xᘁ) ≫ pivotalCap p X = pivotalDimension ℂ p X • 𝟙 _ :=
    quantumDimension_asHom ℂ (p.iso.hom.app X)
  rw [transfer,← closeStrand_precomp,eq]
  have sc : closeStrand (η_ X (Xᘁ)) (pivotalCap p X) (a • (λ_ X).hom) =
      a • closeStrand (η_ X (Xᘁ)) (pivotalCap p X) (λ_ X).hom := by
    simp only [closeStrand,monoidalComp,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,
      Linear.comp_smul]
  rw [sc,mul_smul,← tr]
  congr 1
  unfold closeStrand
  monoidal

end CatLib.FusionCenter
