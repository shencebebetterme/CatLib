/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.PairingsCoherence
public import CatLib.CategoryTheory.Monoidal.Duality.Evaluation
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Pivotal pairs and their rigid tensor product -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- An object equipped with an isomorphism to its double right dual. -/
structure PivotalPair (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] where
  obj : C
  lift : obj ≅ (doubleDual C).obj obj

namespace PivotalPair


instance : Category (PivotalPair C) where
  Hom X Y := {f : X.obj ⟶ Y.obj // f ≫ Y.lift.hom = X.lift.hom ≫ (doubleDual C).map f}
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Functor.map_comp, Category.assoc, g.2, ← Category.assoc, f.2, Category.assoc]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

@[simps] def forget (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] : PivotalPair C ⥤ C where
  obj X := X.obj
  map f := f.1

instance : (forget C).Faithful where
  map_injective := Subtype.ext

/-- An underlying isomorphism intertwining two lifts is an isomorphism of lifts. -/
def isoMk {X Y : PivotalPair C} (e : X.obj ≅ Y.obj)
    (h : e.hom ≫ Y.lift.hom = X.lift.hom ≫ (doubleDual C).map e.hom) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, ← Functor.map_comp]
    simp⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- Tensor product of two normalized lifts. -/
def tensorObj (X Y : PivotalPair C) : PivotalPair C :=
  ⟨X.obj ⊗ Y.obj, ((X.lift ⊗ᵢ Y.lift) ≪≫ doubleDualTensor X.obj Y.obj)⟩

/-- Tensoring two equivariant maps gives an equivariant map. -/
def tensorMap {X X' Y Y' : PivotalPair C} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' := by
  refine ⟨f.1 ⊗ₘ g.1, ?_⟩
  change (f.1 ⊗ₘ g.1) ≫ (X'.lift.hom ⊗ₘ Y'.lift.hom) ≫ _ =
    ((X.lift.hom ⊗ₘ Y.lift.hom) ≫ _) ≫ _
  rw [← Category.assoc, tensorHom_comp_tensorHom, f.2, g.2,
    ← tensorHom_comp_tensorHom, Category.assoc, doubleDualTensor_natural, Category.assoc]

/-- Left and right whiskering have the ambient whiskerings as underlying maps. -/
def whiskerLiftLeft (X : PivotalPair C) {Y Z : PivotalPair C} (f : Y ⟶ Z) :
    tensorObj X Y ⟶ tensorObj X Z := by
  refine ⟨X.obj ◁ f.1, ?_⟩
  have h := (tensorMap (𝟙 X) f).2
  change (𝟙 X.obj ⊗ₘ f.1) ≫ _ = _ ≫ (doubleDual C).map (𝟙 X.obj ⊗ₘ f.1) at h
  simpa only [id_tensorHom] using h

def whiskerLiftRight {X Z : PivotalPair C} (f : X ⟶ Z) (Y : PivotalPair C) :
    tensorObj X Y ⟶ tensorObj Z Y := by
  refine ⟨f.1 ▷ Y.obj, ?_⟩
  have h := (tensorMap f (𝟙 Y)).2
  change (f.1 ⊗ₘ 𝟙 Y.obj) ≫ _ = _ ≫ (doubleDual C).map (f.1 ⊗ₘ 𝟙 Y.obj) at h
  simpa only [tensorHom_id] using h

/-- The unitors and associator are the ambient coherence maps, certified by
their two exact pairings. -/
@[instance_reducible] def coverMonoidalStruct (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] : MonoidalCategoryStruct (PivotalPair C) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := whiskerLiftLeft X g
  whiskerRight f Y := whiskerLiftRight f Y
  tensorHom f g := tensorMap f g
  tensorUnit := ⟨𝟙_ C, doubleDualUnit⟩
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (Pairings.lift_associator X.lift Y.lift Z.lift)
  leftUnitor X := isoMk (λ_ X.obj) (Pairings.lift_left_unitor X.lift)
  rightUnitor X := isoMk (ρ_ X.obj) (Pairings.lift_right_unitor X.lift)

def coverInducingData (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :
    letI := coverMonoidalStruct C
    Monoidal.InducingFunctorData (forget C) := by
  letI := coverMonoidalStruct C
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
instance : MonoidalCategory (PivotalPair C) :=
  letI := coverMonoidalStruct C
  Monoidal.induced (forget C) (coverInducingData C)

/-- The forgetful functor is strong monoidal with identity structural maps. -/
@[instance_reducible] def forgetMonoidal :
    (forget C).Monoidal :=
  letI := coverMonoidalStruct C
  (Monoidal.fromInducedCoreMonoidal (forget C) (coverInducingData C)).toMonoidal


/-- The contragredient comparison equips the right dual with a pivotal pair. -/
def dual (A : PivotalPair C) : PivotalPair C :=
  ⟨A.objᘁ, (dualIso A.lift).symm⟩

instance pairing (A : PivotalPair C) : ExactPairing A (dual A) where
  coevaluation' := ⟨η_ A.obj (A.objᘁ), lift_dual_cup A.lift⟩
  evaluation' := ⟨ε_ A.obj (A.objᘁ), lift_dual_cap A.lift⟩
  evaluation_coevaluation' := Subtype.ext (ExactPairing.evaluation_coevaluation A.obj (A.objᘁ))
  coevaluation_evaluation' := Subtype.ext (ExactPairing.coevaluation_evaluation A.obj (A.objᘁ))

end PivotalPair

end CatLib.FusionCenter
