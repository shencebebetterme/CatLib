/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:14:36 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GeneralizedRotation
public import CatLib.FusionCategory.Indicators.MonodromyTracePairing

/-! # Expressing central rotation on invariant tensors -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Bend the input labelled by the dual of a central object upwards. -/
def externalVector (W : Center C) {S : C} (f : (W.1ᘁ : C) ⟶ S) : 𝟙_ C ⟶ W.1 ⊗ S :=
  η_ W.1 (W.1ᘁ : C) ≫ W.1 ◁ f

omit [RigidCategory C] in
/-- Slide a central strand past a cap. -/
theorem halfBraiding_cap (W : Center C) {B X : C} (cap : B ⊗ X ⟶ 𝟙_ C) :
    𝟙 ((B ⊗ W.1) ⊗ X) ⊗≫ (W.2.β B).inv ▷ X ⊗≫ W.1 ◁ cap ⊗≫ 𝟙 W.1 =
      𝟙 _ ⊗≫ B ◁ (W.2.β X).hom ⊗≫ cap ▷ W.1 ⊗≫ 𝟙 W.1 := by
  have h := W.2.naturality cap
  rw [halfBraiding_unit W] at h
  calc
    _ = 𝟙 _ ⊗≫ (W.2.β B).inv ▷ X ⊗≫ (W.1 ◁ cap ≫ ((ρ_ W.1).hom ≫ (λ_ W.1).inv)) ⊗≫
        𝟙 W.1 := by monoidal
    _ = 𝟙 _ ⊗≫ ((W.2.β B).inv ≫ (W.2.β B).hom) ▷ X ⊗≫ B ◁ (W.2.β X).hom ⊗≫
        cap ▷ W.1 ⊗≫ 𝟙 W.1 := by rw [h,W.2.monoidal]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- Tensor adjunction transports the rotation around a central input to the
ordinary rotation of a vector with a half-braiding on the moving output. -/
theorem externalVector_centralRotateWith (W : Center C) {X Y B : C}
    (cup : 𝟙_ C ⟶ B ⊗ X) (cap : B ⊗ X ⟶ 𝟙_ C) (f : (W.1ᘁ : C) ⟶ X ⊗ Y) :
    let D := (Wᘁ : Center C)
    let a : 𝟙_ C ⟶ X ⊗ (W.1 ⊗ Y) :=
      externalVector W f ⊗≫ (W.2.β X).hom ▷ Y ⊗≫ 𝟙 _
    externalVector W (centralRotateWith D cup cap f) =
      rotateFormWith cup cap a ≫ (α_ W.1 Y X).hom := by
  intro D a
  let c := η_ W.1 (W.1ᘁ : C)
  let tail (h : B ⟶ W.1 ⊗ (B ⊗ D.1)) : 𝟙_ C ⟶ W.1 ⊗ (Y ⊗ X) :=
    cup ⊗≫ h ▷ X ⊗≫ (W.1 ◁ (B ◁ f)) ▷ X ⊗≫ (W.1 ◁ (cap ▷ Y)) ▷ X ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (c ▷ (𝟙_ C) ≫ (W.1 ⊗ (W.1ᘁ : C)) ◁ cup) ⊗≫
        (W.1 ◁ (D.2.β B).hom) ▷ X ⊗≫
        (W.1 ◁ (B ◁ f)) ▷ X ⊗≫ (W.1 ◁ (cap ▷ Y)) ▷ X ⊗≫ 𝟙 _ := by
      dsimp only [externalVector,centralRotateWith,c]; monoidal
    _ = tail (𝟙 B ⊗≫ c ▷ B ⊗≫ W.1 ◁ (D.2.β B).hom ⊗≫ 𝟙 _) := by
      rw [←whisker_exchange c cup]; dsimp only [tail]; monoidal
    _ = tail (𝟙 B ⊗≫ B ◁ c ⊗≫ (W.2.β B).inv ▷ D.1 ⊗≫ 𝟙 _) :=
      congrArg tail (coevaluation_halfBraiding W B).symm
    _ = cup ⊗≫ (B ◁ c) ▷ X ⊗≫
        (((W.2.β B).inv ▷ (W.1ᘁ : C)) ≫ (W.1 ⊗ B) ◁ f) ▷ X ⊗≫
        (W.1 ◁ (cap ▷ Y)) ▷ X ⊗≫ 𝟙 _ := by dsimp only [tail]; monoidal
    _ = cup ⊗≫ (B ◁ c) ▷ X ⊗≫ ((B ⊗ W.1) ◁ f) ▷ X ⊗≫
        (𝟙 ((B ⊗ W.1) ⊗ X) ⊗≫ (W.2.β B).inv ▷ X ⊗≫ W.1 ◁ cap ⊗≫ 𝟙 W.1) ▷ Y ▷ X ⊗≫
        𝟙 _ := by rw [←whisker_exchange (W.2.β B).inv f]; monoidal
    _ = _ := by
      rw [halfBraiding_cap W cap]
      dsimp only [rotateFormWith,a,externalVector,c]; monoidal

/-- The vectorization of a centrally labelled morphism is the linear tensor
adjunction, including the canonical unitor on its source. -/
def externalVectorEquiv (k : Type*) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (W : Center C) (S : C) :
    ((W.1ᘁ : C) ⟶ S) ≃ₗ[k] (𝟙_ C ⟶ W.1 ⊗ S) :=
  Linear.homCongr k (ρ_ (W.1ᘁ : C)).symm (Iso.refl S) ≪≫ₗ
    tensorLeftHomLinearEquiv k (𝟙_ C) W.1 (W.1ᘁ : C) S

theorem externalVectorEquiv_apply (k : Type*) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (W : Center C) {S : C} (f : (W.1ᘁ : C) ⟶ S) :
    externalVectorEquiv k W S f = externalVector W f := by
  change (λ_ (𝟙_ C)).inv ≫ η_ W.1 (W.1ᘁ : C) ▷ 𝟙_ C ≫
    (α_ W.1 (W.1ᘁ : C) (𝟙_ C)).hom ≫ W.1 ◁ (((ρ_ (W.1ᘁ : C)).hom ≫ f) ≫ 𝟙 S) = _
  dsimp only [externalVector]; monoidal

theorem externalVector_postcomp (W : Center C) {S T : C} (f : (W.1ᘁ : C) ⟶ S) (g : S ⟶ T) :
    externalVector W (f ≫ g) = externalVector W f ≫ W.1 ◁ g := by simp [externalVector]

/-- The backwards rotation on vectorized morphisms moves the last letter out
of the vector and past the external central strand. -/
theorem externalVector_centralRotate_back (W : Center C) (p : PivotalStructure C) (V U : C)
    (a : 𝟙_ C ⟶ W.1 ⊗ (U ⊗ (Vᘁ : C))) (f : (W.1ᘁ : C) ⟶ (Vᘁ : C) ⊗ U)
    (ident : externalVector W f =
      rotateLastForm p (a ≫ (α_ W.1 U (Vᘁ : C)).inv) ≫ (α_ (Vᘁ : C) W.1 U).inv ≫
      (W.2.β (Vᘁ : C)).inv ▷ U ≫ (α_ W.1 (Vᘁ : C) U).hom) :
    externalVector W (centralRotate (Wᘁ : Center C) p (Vᘁ : C) U f) = a := by
  let T := (Vᘁ : C)
  rw [centralRotate,externalVector_centralRotateWith,ident]
  let z := rotateLastForm p (a ≫ (α_ W.1 U T).inv)
  have same : (z ≫ (α_ T W.1 U).inv ≫ (W.2.β T).inv ▷ U ≫ (α_ W.1 T U).hom) ⊗≫
        (W.2.β T).hom ▷ U ⊗≫ 𝟙 (T ⊗ (W.1 ⊗ U)) = z := by
    calc
      _ = z ⊗≫ ((W.2.β T).inv ≫ (W.2.β T).hom) ▷ U ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  change rotateForm p T (W.1 ⊗ U) _ ≫ (α_ W.1 U T).hom = a
  rw [same,show rotateForm p T (W.1 ⊗ U) z = _ from
    rotateForm_rotateLast p (Iso.ext (pivotal_unit_component p)) (a ≫ (α_ W.1 U T).inv)]
  simp

omit [RigidCategory C] in
/-- A map of central input objects commutes with rotation of any output. -/
theorem centralRotateWith_precomp {A B : Center C} (u : A ⟶ B) {X Y D : C}
    (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C) (f : B.1 ⟶ X ⊗ Y) :
    centralRotateWith A cup cap (u.f ≫ f) = u.f ≫ centralRotateWith B cup cap f := by
  calc
    _ = 𝟙 _ ⊗≫ A.1 ◁ cup ⊗≫ ((A.2.β D).hom ≫ D ◁ u.f) ▷ X ⊗≫
        (D ◁ f) ▷ X ⊗≫ (cap ▷ Y) ▷ X ⊗≫ 𝟙 _ := by dsimp only [centralRotateWith]; monoidal
    _ = 𝟙 _ ⊗≫ (A.1 ◁ cup ≫ u.f ▷ (D ⊗ X)) ⊗≫ (B.2.β D).hom ▷ X ⊗≫
        (D ◁ f) ▷ X ⊗≫ (cap ▷ Y) ▷ X ⊗≫ 𝟙 _ := by rw [←u.comm D]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [centralRotateWith]; monoidal

end CatLib.FusionCenter
