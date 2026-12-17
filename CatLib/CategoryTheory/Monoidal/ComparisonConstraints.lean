/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:52:46 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Multifunctor

/-! # Pulling back coherence along a fully faithful functor

Suppose a fully faithful functor F is equipped with a natural comparison
F(X) ⊗ F(Y) ≅ F(X ⊗ Y) and a unit comparison 𝟙 ≅ F(𝟙). Conjugation by
these comparisons pulls back the associator and unitors. The resulting monoidal
structure keeps the given bifunctor and makes F strong monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorComparison
open CategoryTheory CategoryTheory.MonoidalCategory
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Full] [F.Faithful] (ε : 𝟙_ D ≅ F.obj (𝟙_ C)) (μ : curriedTensorPre F ≅ curriedTensorPost F)
local notation "m" => fun X Y => Iso.app (Iso.app μ X) Y

/-- Pull back α_{FX,FY,FZ} along the two iterated tensor comparisons. -/
def associator (X Y Z : C) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) :=
  F.preimageIso ((m (X ⊗ Y) Z).symm ≪≫ ((m X Y).symm ⊗ᵢ Iso.refl _) ≪≫
    α_ (F.obj X) (F.obj Y) (F.obj Z) ≪≫ (Iso.refl _ ⊗ᵢ m Y Z) ≪≫ m X (Y ⊗ Z))

/-- The left unit constraint induced by ε and μ. -/
def leftUnitor (X : C) : 𝟙_ C ⊗ X ≅ X :=
  F.preimageIso ((m (𝟙_ C) X).symm ≪≫ (ε.symm ⊗ᵢ Iso.refl _) ≪≫ λ_ (F.obj X))

/-- The right unit constraint induced by ε and μ. -/
def rightUnitor (X : C) : X ⊗ 𝟙_ C ≅ X :=
  F.preimageIso ((m X (𝟙_ C)).symm ≪≫ (Iso.refl _ ⊗ᵢ ε.symm) ≪≫ ρ_ (F.obj X))

/-- The original tensor product with the pulled-back associator and unitors. -/
@[instance_reducible] def categoryStruct : MonoidalCategoryStruct C :=
  { (inferInstance : MonoidalCategoryStruct C) with
    associator := associator F μ
    leftUnitor := leftUnitor F ε μ
    rightUnitor := rightUnitor F ε μ }

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of μ intertwines the tensor products of morphisms. -/
def inducingData :
    letI := categoryStruct F ε μ
    Monoidal.InducingFunctorData F := by
  have hL (X : C) {Y Z : C} (g : Y ⟶ Z) :
      F.obj X ◁ F.map g ≫ (m X Z).hom = (m X Y).hom ≫ F.map (X ◁ g) :=
    (μ.hom.app X).naturality g
  have hR {X Y : C} (f : X ⟶ Y) (Z : C) :
      F.map f ▷ F.obj Z ≫ (m Y Z).hom = (m X Z).hom ≫ F.map (f ▷ Z) :=
    congrArg (fun a => NatTrans.app a Z) (μ.hom.naturality f)
  have hT {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
      (F.map f ⊗ₘ F.map g) ≫ (m Y W).hom = (m X Z).hom ≫ F.map (f ⊗ₘ g) := by
    rw [tensorHom_def, tensorHom_def, F.map_comp, Category.assoc, hL, ← Category.assoc, hR, Category.assoc]
  letI := categoryStruct F ε μ
  refine {
    μIso := m
    εIso := ε
    whiskerLeft_eq := fun X {_ _} f => ((Iso.inv_comp_eq _).mpr (hL X f)).symm
    whiskerRight_eq := fun f Y => ((Iso.inv_comp_eq _).mpr (hR f Y)).symm
    tensorHom_eq := fun f g => ((Iso.inv_comp_eq _).mpr (hT f g)).symm
    associator_eq := fun X Y Z => ?_
    leftUnitor_eq := fun X => ?_
    rightUnitor_eq := fun X => ?_ }
  · change F.map (F.preimage _) = _
    simp
    rfl
  · change F.map (F.preimage _) = _
    simp
    rfl
  · change F.map (F.preimage _) = _
    simp
    rfl

/-- The induced associator satisfies the pentagon and the unitors satisfy the triangle. -/
@[instance_reducible] def monoidalCategory : MonoidalCategory C :=
  letI := categoryStruct F ε μ
  Monoidal.induced F (inducingData F ε μ)

/-- With this coherence, F is strong monoidal with its original tensor and unit comparisons. -/
@[instance_reducible] def monoidalFunctor :
    letI := monoidalCategory F ε μ
    F.Monoidal :=
  letI := categoryStruct F ε μ
  Monoidal.fromInducedMonoidal F (inducingData F ε μ)

include ε in
theorem associator_naturality {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (associator F μ X' Y' Z').hom =
      (associator F μ X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  (monoidalCategory F ε μ).associator_naturality f g h

include ε in
theorem pentagon (W X Y Z : C) :
    (associator F μ W X Y).hom ▷ Z ≫ (associator F μ W (X ⊗ Y) Z).hom ≫ W ◁ (associator F μ X Y Z).hom =
      (associator F μ (W ⊗ X) Y Z).hom ≫ (associator F μ W X (Y ⊗ Z)).hom :=
  (monoidalCategory F ε μ).pentagon W X Y Z

theorem triangle (X Y : C) :
    (associator F μ X (𝟙_ C) Y).hom ≫ X ◁ (leftUnitor F ε μ Y).hom = (rightUnitor F ε μ X).hom ▷ Y :=
  (monoidalCategory F ε μ).triangle X Y

/-- The tensor comparison intertwines the pulled-back and target associators. -/
theorem associativity (X Y Z : C) :
    (m X Y).hom ▷ F.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ F.map (associator F μ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom := by
  simp [associator, tensorIso_hom]
  rw [← Category.assoc, ← comp_whiskerRight]
  simp

/-- The comparison ε intertwines the pulled-back and target left unitors. -/
theorem left_unitality (X : C) :
    (λ_ (F.obj X)).hom = ε.hom ▷ F.obj X ≫ (m (𝟙_ C) X).hom ≫ F.map (leftUnitor F ε μ X).hom := by
  simp [leftUnitor, tensorIso_hom]

/-- The comparison ε intertwines the pulled-back and target right unitors. -/
theorem right_unitality (X : C) :
    (ρ_ (F.obj X)).hom = F.obj X ◁ ε.hom ≫ (m X (𝟙_ C)).hom ≫ F.map (rightUnitor F ε μ X).hom := by
  simp [rightUnitor, tensorIso_hom]

end CatLib.TensorComparison
