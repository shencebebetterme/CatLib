/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SphericalCoverEquivalence
public import CatLib.CategoryTheory.Monoidal.Duality.PairingsCoherence
public import CatLib.TensorCategory.Sphericalization.SphericalChannels
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # The monoidal category of normalized double-dual lifts -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.SphericalCover

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C} (hδ : FourthDualTensorCompatible δ)

/-- Tensor product of two normalized lifts. -/
def tensorObj (X Y : SphericalCover δ) : SphericalCover δ :=
  ⟨X.obj ⊗ Y.obj, X.lift.tensor hδ Y.lift⟩

/-- Tensoring two equivariant maps gives an equivariant map. -/
def tensorMap {X X' Y Y' : SphericalCover δ} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj hδ X Y ⟶ tensorObj hδ X' Y' := by
  refine ⟨f.1 ⊗ₘ g.1, ?_⟩
  change (f.1 ⊗ₘ g.1) ≫ (X'.lift.1.hom ⊗ₘ Y'.lift.1.hom) ≫ _ =
    ((X.lift.1.hom ⊗ₘ Y.lift.1.hom) ≫ _) ≫ _
  rw [← Category.assoc, tensorHom_comp_tensorHom, f.2, g.2,
    ← tensorHom_comp_tensorHom, Category.assoc, doubleDualTensor_natural, Category.assoc]

/-- Left and right whiskering have the ambient whiskerings as underlying maps. -/
def whiskerLiftLeft (X : SphericalCover δ) {Y Z : SphericalCover δ} (f : Y ⟶ Z) :
    tensorObj hδ X Y ⟶ tensorObj hδ X Z := by
  refine ⟨X.obj ◁ f.1, ?_⟩
  have h := (tensorMap hδ (𝟙 X) f).2
  change (𝟙 X.obj ⊗ₘ f.1) ≫ _ = _ ≫ (doubleDual C).map (𝟙 X.obj ⊗ₘ f.1) at h
  simpa only [id_tensorHom] using h

def whiskerLiftRight {X Z : SphericalCover δ} (f : X ⟶ Z) (Y : SphericalCover δ) :
    tensorObj hδ X Y ⟶ tensorObj hδ Z Y := by
  refine ⟨f.1 ▷ Y.obj, ?_⟩
  have h := (tensorMap hδ f (𝟙 Y)).2
  change (f.1 ⊗ₘ 𝟙 Y.obj) ≫ _ = _ ≫ (doubleDual C).map (f.1 ⊗ₘ 𝟙 Y.obj) at h
  simpa only [tensorHom_id] using h

variable (u : NormalizedLift (𝟙_ C) (δ.app (𝟙_ C)))
  (hu : u.1 = doubleDualUnit)

/-- The unitors and associator are the ambient coherence maps, certified by
their two exact pairings. -/
@[instance_reducible] def coverMonoidalStruct : MonoidalCategoryStruct (SphericalCover δ) where
  tensorObj := tensorObj hδ
  whiskerLeft X _ _ g := whiskerLiftLeft hδ X g
  whiskerRight f Y := whiskerLiftRight hδ f Y
  tensorHom f g := tensorMap hδ f g
  tensorUnit := ⟨𝟙_ C, u⟩
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (Pairings.lift_associator X.lift.1 Y.lift.1 Z.lift.1)
  leftUnitor X := isoMk (λ_ X.obj) (by
    change (λ_ X.obj).hom ≫ X.lift.1.hom = ((u.1 ⊗ᵢ X.lift.1) ≪≫ _).hom ≫ _
    rw [hu]; exact Pairings.lift_left_unitor X.lift.1)
  rightUnitor X := isoMk (ρ_ X.obj) (by
    change (ρ_ X.obj).hom ≫ X.lift.1.hom = ((X.lift.1 ⊗ᵢ u.1) ≪≫ _).hom ≫ _
    rw [hu]; exact Pairings.lift_right_unitor X.lift.1)

def coverInducingData :
    letI := coverMonoidalStruct hδ u hu
    Monoidal.InducingFunctorData (forget δ) := by
  letI := coverMonoidalStruct hδ u hu
  exact {
    μIso := fun _ _ => Iso.refl _
    εIso := Iso.refl _
    whiskerLeft_eq := fun X {Y Y'} f => by
      change X.obj ◁ f.1 = 𝟙 _ ≫ X.obj ◁ f.1 ≫ 𝟙 _
      simp
    whiskerRight_eq := fun {X X'} f Y => by
      change f.1 ▷ Y.obj = 𝟙 _ ≫ f.1 ▷ Y.obj ≫ 𝟙 _
      simp
    tensorHom_eq := fun {_ _ _ _} f g => by
      simp
      change (f.1 ⊗ₘ g.1) = 𝟙 _ ≫ (f.1 ⊗ₘ g.1)
      simp
    associator_eq := fun X Y Z => by
      simp
      change (α_ X.obj Y.obj Z.obj).hom = 𝟙 _ ≫ 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ (α_ X.obj Y.obj Z.obj).hom
      simp
    leftUnitor_eq := fun X => by
      simp
      change (λ_ X.obj).hom = 𝟙 _ ≫ 𝟙 (𝟙_ C) ▷ X.obj ≫ (λ_ X.obj).hom
      simp
    rightUnitor_eq := fun X => by
      simp
      change (ρ_ X.obj).hom = 𝟙 _ ≫ X.obj ◁ 𝟙 (𝟙_ C) ≫ (ρ_ X.obj).hom
      simp }

/-- The monoidal category structure on the sphericalization. -/
@[instance_reducible] def coverMonoidal : MonoidalCategory (SphericalCover δ) :=
  letI := coverMonoidalStruct hδ u hu
  Monoidal.induced (forget δ) (coverInducingData hδ u hu)

/-- The forgetful functor is strong monoidal with identity structural maps. -/
@[instance_reducible] def forgetMonoidal :
    letI := coverMonoidal hδ u hu
    (forget δ).Monoidal :=
  letI := coverMonoidalStruct hδ u hu
  letI := coverMonoidal hδ u hu
  (Monoidal.fromInducedCoreMonoidal (forget δ) (coverInducingData hδ u hu)).toMonoidal

end CatLib.SphericalCover
