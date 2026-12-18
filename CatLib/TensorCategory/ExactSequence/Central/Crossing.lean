/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:36:23 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Projection

/-! # Lifting a right adjoint to the relative center -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace RelativeCenter
open TensorFunctor RelativeHalfBraiding
variable [ProjectionFormula a] (P : RelativeCenter F)

def rightCrossing (X : C) : R.obj P.1 ⊗ X ≅ X ⊗ R.obj P.1 :=
  asIso (projRight a P.1 X) ≪≫ R.mapIso (P.2.β X) ≪≫ (asIso (projLeft a X P.1)).symm

@[reassoc] theorem rightCrossing_counit (X : C) :
    (mapCrossing F (rightCrossing a P X)).hom ≫ F.obj X ◁ a.counit.app P.1 =
      a.counit.app P.1 ▷ F.obj X ≫ (P.2.β X).hom := by
  rw [mapCrossing_hom,assoc,assoc,← projLeft_counit,← F.map_comp_assoc]
  change μ F _ _ ≫ F.map (_ ≫ (asIso (projLeft a X P.1)).hom) ≫ _ = _
  simp only [rightCrossing,Iso.trans_hom,Iso.symm_hom,assoc,Iso.inv_hom_id,comp_id,
    Functor.mapIso_hom]
  simp only [asIso_hom,F.map_comp,assoc]
  erw [a.counit.naturality,projRight_counit_assoc,μ_δ_assoc]
  rfl

theorem right_ext {Z X Y : C} {f g : Z ⊗ X ⟶ Y ⊗ R.obj P.1}
    (e : μ F Z X ≫ F.map f ≫ δ F Y (R.obj P.1) ≫ F.obj Y ◁ a.counit.app P.1 =
      μ F Z X ≫ F.map g ≫ δ F Y (R.obj P.1) ≫ F.obj Y ◁ a.counit.app P.1) :
    f = g := by
  apply (cancel_mono (projLeft a Y P.1)).mp
  apply (a.homEquiv _ _).symm.injective
  apply (cancel_epi (μ F Z X)).mp
  simpa only [Adjunction.homEquiv_counit,F.map_comp,assoc,projLeft_counit] using e

theorem rightCrossing_natural {X Y : C} (f : X ⟶ Y) :
    R.obj P.1 ◁ f ≫ (rightCrossing a P Y).hom =
      (rightCrossing a P X).hom ≫ f ▷ R.obj P.1 := by
  apply right_ext a P
  simp only [F.map_comp, assoc, ← μ_natural_right_assoc, ← δ_natural_left_assoc]
  have hx := rightCrossing_counit_assoc a P X (F.map f ▷ P.1)
  have hy := rightCrossing_counit a P Y
  simp only [mapCrossing_hom,assoc] at hx hy
  rw [hy]
  erw [whisker_exchange_assoc (a.counit.app P.1) (F.map f), P.2.naturality]
  erw [← whisker_exchange (F.map f) (a.counit.app P.1)]
  exact hx.symm

theorem rightCrossing_tensor (X Y : C) :
    rightCrossing a P (X ⊗ Y) = crossTests (rightCrossing a P X) (rightCrossing a P Y) := by
  apply Iso.ext
  apply right_ext a P
  rw [← mapCrossing_hom_assoc,← mapCrossing_hom_assoc,rightCrossing_counit]
  apply (cancel_epi (F.obj (R.obj P.1) ◁ μ F X Y)).mp
  have w : P.1 ◁ μ F X Y ≫ (P.2.β (X ⊗ Y)).hom =
      (crossTests (P.2.β X) (P.2.β Y)).hom ≫ μ F X Y ▷ P.1 := by
    simpa [crossTests] using P.2.monoidal X Y
  rw [← assoc _ (mapCrossing F _).hom,mapCrossTests,assoc]
  erw [whisker_exchange_assoc (a.counit.app P.1) (μ F X Y),w,
    ← whisker_exchange (μ F X Y) (a.counit.app P.1)]
  exact crossTests_comm_assoc _ (rightCrossing_counit a P X).symm
    (rightCrossing_counit a P Y).symm _

def rightObj : Center C := ⟨R.obj P.1, {
  β := rightCrossing a P
  monoidal X Y := congrArg Iso.hom (rightCrossing_tensor a P X Y)
  naturality f := rightCrossing_natural a P f }⟩

end RelativeCenter
end CatLib
