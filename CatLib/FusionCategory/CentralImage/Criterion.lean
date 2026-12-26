/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:51:50 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Reconstruction
public import CatLib.FusionCategory.Witt.CentralFunctor
public import CatLib.TensorCategory.Condensation.AlgebraIso
public import CatLib.TensorCategory.ImageFactorization

/-! # The condition at the unit survives corestriction to the tensor image -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v u w
variable {C : Type u} {B : Type w} [Category.{v} C] [Category.{v} B]
    [MonoidalCategory C] [MonoidalCategory B] {F : C ⥤ B} [F.Monoidal]
    {I : B ⥤ C} (a : F ⊣ I)
local notation "H" => unitInternalHom a
local notation "L" => inducedUnitAlgebra a
open FusionCenter
variable [BraidedCategory C]

def UnitCrossing (F : C ⥤ B) [F.Monoidal] : Prop :=
  ∀ (X A : C) (g : F.obj A ⟶ 𝟙_ B),
    F.map (β_ X A).inv ≫ Functor.OplaxMonoidal.δ F X A ≫ F.obj X ◁ g =
      Functor.OplaxMonoidal.δ F A X ≫ g ▷ F.obj X ≫ (λ_ _).hom ≫ (ρ_ _).inv

open Functor.OplaxMonoidal Functor.Monoidal Category

theorem UnitCrossing.negative [RigidCategory C] (p : UnitCrossing F) (X : C) :
    ((CentralMonObj.crossing (L).X).β X).hom = (β_ X (L).X).inv := by
  apply (cancel_mono (leftFormula a X (𝟙_ B)).hom).mp
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,F.map_comp,F.map_comp,
    assoc,assoc,leftFormula_counit]
  exact (cross_unit_counit a X).trans (p X (L).X (a.counit.app (𝟙_ B))).symm

theorem UnitCrossing.lift (J : C ⥤ Center B) [J.Braided] : UnitCrossing (J ⋙ Center.forget B) := by
  intro Z A g
  let P := J ⋙ Center.forget B
  have br : μ P Z A ≫ P.map (β_ Z A).hom = ((J.obj Z).2.β (J.obj A).1).hom ≫ μ P A Z := by
    change (𝟙 _ ≫ (μ J Z A).f) ≫ (J.map (β_ Z A).hom).f = _ ≫ 𝟙 _ ≫ (μ J A Z).f
    simp only [Category.id_comp]
    exact congrArg Center.Hom.f (Functor.LaxBraided.braided (F := J) Z A)
  apply (cancel_epi (μ P Z A ≫ P.map (β_ Z A).hom)).mp
  change _ ≫ P.map (β_ Z A).inv ≫ δ P Z A ≫ P.obj Z ◁ g =
    (μ P Z A ≫ P.map (β_ Z A).hom) ≫ δ P A Z ≫ g ▷ P.obj Z ≫ (λ_ _).hom ≫ (ρ_ _).inv
  rw [assoc,← P.map_comp_assoc,Iso.hom_inv_id,P.map_id,id_comp,μ_δ_assoc,br,assoc,μ_δ_assoc]
  erw [← (J.obj Z).2.naturality_assoc g,HalfBraiding.β_unit_hom]
  change (J.obj Z).1 ◁ g = (J.obj Z).1 ◁ g ≫
    ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (λ_ _).hom ≫ (ρ_ _).inv
  simp

theorem UnitCrossing.corestrict [(subquotientImage F).IsMonoidal] (p : UnitCrossing F) :
    UnitCrossing (subquotientImage.corestrict F) := by
  intro Z A g
  apply (subquotientImage F).ι.map_injective
  exact p Z A g.hom

end CatLib.TensorFunctor
