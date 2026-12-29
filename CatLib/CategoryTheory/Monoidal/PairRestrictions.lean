/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:06:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativePairPresentation
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.CategoryTheory.Monoidal.UnitSections

/-! # Restricting a monoidal functor on a product

The two unit sections have canonical relative crossings. The tensorator
of any monoidal functor on the product transports these crossings and
identifies the original functor with the product of its restrictions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal RelativeHalfBraiding
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]

/-- A tensor functor carries a relative half-braiding to one relative
to the composite. -/
def RelativeHalfBraiding.postcompose (F : D ⥤ P) [F.Monoidal]
    {L : C ⥤ D} [L.Monoidal] {Z : D} (a : RelativeHalfBraiding L Z) :
    RelativeHalfBraiding (L ⋙ F) (F.obj Z) where
  β X := mapCrossing F (a.β X)
  naturality f := by
    simp only [Functor.comp_map,mapCrossing_hom,μ_natural_right_assoc]
    rw [← F.map_comp_assoc,a.naturality,F.map_comp]
    simp only [Category.assoc,δ_natural_left]
  monoidal X Y := by
    have t : Z ◁ μ L X Y ≫ (a.β (X ⊗ Y)).hom =
        (crossTests (a.β X) (a.β Y)).hom ≫ μ L X Y ▷ Z := by
      simpa only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
        whiskerRightIso_hom,assoc,μIso_hom] using a.monoidal X Y
    have h : F.obj Z ◁ F.map (μ L X Y) ≫ (mapCrossing F (a.β (X ⊗ Y))).hom =
        (mapCrossing F (crossTests (a.β X) (a.β Y))).hom ≫ F.map (μ L X Y) ▷ F.obj Z := by
      simp only [mapCrossing_hom,μ_natural_right_assoc]
      rw [← F.map_comp_assoc,t,F.map_comp]
      simp only [assoc,δ_natural_left]
    rw [μIso_hom,comp_μ,whiskerLeft_comp,assoc,h,← assoc,mapCrossTests]
    simp only [comp_whiskerRight,crossTests,Iso.trans_hom,
      Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc,Functor.comp_obj]

namespace PairInterchange
local notation "L" => Prod.sectL C (𝟙_ D)
local notation "R" => Prod.sectR (𝟙_ C) D

def sectionSwap (X : C) (Y : D) : (L).obj X ⊗ (R).obj Y ≅ (R).obj Y ⊗ (L).obj X :=
  ((ρ_ X) ≪≫ (λ_ X).symm).prod ((λ_ Y) ≪≫ (ρ_ Y).symm)

theorem sectionSwap_unit_test (X : C) :
    X ◁ (λ_ (𝟙_ C)).hom ≫ ((ρ_ X).hom ≫ (λ_ X).inv) =
      (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ▷ (𝟙_ C) ≫
      (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ (𝟙_ C) ◁ ((ρ_ X).hom ≫ (λ_ X).inv) ≫
      (α_ _ _ _).inv ≫ (λ_ (𝟙_ C)).hom ▷ X := by monoidal

theorem sectionSwap_unit_cross (Y Z : C) :
    (𝟙_ C) ◁ 𝟙 (Y ⊗ Z) ≫ ((λ_ _).hom ≫ (ρ_ _).inv) =
      (α_ (𝟙_ C) Y Z).inv ≫ ((λ_ Y).hom ≫ (ρ_ Y).inv) ▷ Z ≫ (α_ _ _ _).hom ≫
      Y ◁ ((λ_ Z).hom ≫ (ρ_ Z).inv) ≫ (α_ _ _ _).inv ≫ 𝟙 (Y ⊗ Z) ▷ (𝟙_ C) := by
  monoidal

def sectionLeft (X : C) : RelativeHalfBraiding (R) ((L).obj X) where
  β Y := sectionSwap X Y
  naturality f := by
    apply Prod.ext <;> simp [sectionSwap,Prod.sectL,Prod.sectR]
  monoidal Y Z := Prod.ext (sectionSwap_unit_test X) (sectionSwap_unit_cross Y Z)

def sectionRight (Y : D) : RelativeHalfBraiding (L) ((R).obj Y) where
  β X := (sectionSwap X Y).symm
  naturality f := by
    apply Prod.ext <;> simp [sectionSwap,Prod.sectL,Prod.sectR]
  monoidal X Z := Prod.ext (sectionSwap_unit_cross X Z) (sectionSwap_unit_test Y)

/-- The middle exchange commutes with the fourfold tensor comparison. -/
@[reassoc] theorem mapInterchange (F : C ⥤ P) [F.Monoidal] (A : C) {B S : C} (T : C)
    (b : B ⊗ S ≅ S ⊗ B) :
    (μ F A B ⊗ₘ μ F S T) ≫ μ F _ _ ≫ F.map (interchangeMap A T b) =
      interchangeMap (F.obj A) (F.obj T) (mapCrossing F b) ≫
        (μ F A S ⊗ₘ μ F B T) ≫ μ F _ _ := by
  simp only [interchangeMap,mapCrossing_hom,F.map_comp,map_associator,map_associator_inv,
    map_whiskerLeft,map_whiskerRight,assoc,whiskerLeft_comp,comp_whiskerRight]
  simp only [μ_δ_assoc,whiskerLeft_μ_δ_assoc]
  rw [tensorHom_def',assoc,whiskerRight_μ_δ_assoc,associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc,whiskerLeft_μ_δ,whiskerLeft_id,id_comp,
    associator_inv_naturality_right_assoc,tensorHom_def',assoc]

def orderedPair (a : C × D) : (R).obj a.2 ⊗ (L).obj a.1 ≅ a :=
  (λ_ a.1).prod (ρ_ a.2)

theorem orderedPair_naturality {a b : C × D} (f : a ⟶ b) :
    ((R).map f.2 ⊗ₘ (L).map f.1) ≫ (orderedPair b).hom = (orderedPair a).hom ≫ f := by
  apply Prod.ext <;> simp [orderedPair,Prod.sectL,Prod.sectR]

theorem orderedPair_tensor (a b : C × D) :
    interchangeMap ((R).obj a.2) ((L).obj b.1) (sectionSwap a.1 b.2) ≫
      (μ (R) a.2 b.2 ⊗ₘ μ (L) a.1 b.1) ≫ (orderedPair (a ⊗ b)).hom =
        ((orderedPair a).hom ⊗ₘ (orderedPair b).hom) := by
  apply Prod.ext
  · change interchangeMap (𝟙_ C) b.1 ((ρ_ a.1) ≪≫ (λ_ a.1).symm) ≫
      ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (a.1 ⊗ b.1)) ≫ (λ_ (a.1 ⊗ b.1)).hom =
        ((λ_ a.1).hom ⊗ₘ (λ_ b.1).hom)
    simp only [interchangeMap,Iso.trans_hom,Iso.symm_hom]
    monoidal
  · change interchangeMap a.2 (𝟙_ D) ((λ_ b.2) ≪≫ (ρ_ b.2).symm) ≫
      (𝟙 (a.2 ⊗ b.2) ⊗ₘ (λ_ (𝟙_ D)).hom) ≫ (ρ_ (a.2 ⊗ b.2)).hom =
        ((ρ_ a.2).hom ⊗ₘ (ρ_ b.2).hom)
    simp only [interchangeMap,Iso.trans_hom,Iso.symm_hom]
    monoidal

variable (F : C × D ⥤ P) [F.Monoidal]

def orderedIso (a : C × D) : F.obj ((R).obj a.2) ⊗ F.obj ((L).obj a.1) ≅ F.obj a :=
  μIso F _ _ ≪≫ F.mapIso (orderedPair a)

theorem orderedIso_naturality {a b : C × D} (f : a ⟶ b) :
    (F.map ((R).map f.2) ⊗ₘ F.map ((L).map f.1)) ≫ (orderedIso F b).hom =
      (orderedIso F a).hom ≫ F.map f := by
  simp only [orderedIso,Iso.trans_hom,μIso_hom,Functor.mapIso_hom,assoc]
  rw [μ_natural_assoc,← F.map_comp,orderedPair_naturality,F.map_comp]

theorem orderedIso_tensor (a b : C × D) :
    interchangeMap (F.obj ((R).obj a.2)) (F.obj ((L).obj b.1))
        (mapCrossing F (sectionSwap a.1 b.2)) ≫
      (μ ((R) ⋙ F) a.2 b.2 ⊗ₘ μ ((L) ⋙ F) a.1 b.1) ≫ (orderedIso F (a ⊗ b)).hom =
        ((orderedIso F a).hom ⊗ₘ (orderedIso F b).hom) ≫ μ F a b := by
  simp only [orderedIso,Iso.trans_hom,μIso_hom,Functor.mapIso_hom,comp_μ,
    ← tensorHom_comp_tensorHom,assoc,μ_natural]
  erw [μ_natural_assoc,← mapInterchange_assoc,← F.map_comp,← F.map_comp,orderedPair_tensor]

/-- An interchange given by the section swap presents the joint functor. -/
def Presentation.ofRestrictions (s : PairInterchange ((L) ⋙ F) ((R) ⋙ F))
    (swap : ∀ X Y, s.swap X Y = mapCrossing F (sectionSwap X Y)) : s.Presentation F where
  iso a := (orderedIso F a).symm
  naturality {a b} f := by
    apply (cancel_epi (orderedIso F a).hom).mp
    apply (cancel_mono (orderedIso F b).hom).mp
    simp only [Iso.symm_hom,assoc,Iso.inv_hom_id,comp_id,Iso.hom_inv_id_assoc]
    exact (orderedIso_naturality F f).symm
  tensor a b := by
    apply (cancel_epi ((orderedIso F a).hom ⊗ₘ (orderedIso F b).hom)).mp
    apply (cancel_mono (orderedIso F (a ⊗ b)).hom).mp
    simp only [Iso.symm_hom,assoc,Iso.inv_hom_id,comp_id,tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id,id_tensorHom_id,id_comp,join,swap,Functor.comp_obj]
    exact (orderedIso_tensor F a b).symm

end PairInterchange
end CatLib
