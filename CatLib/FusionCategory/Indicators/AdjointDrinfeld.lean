/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:40:15 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.AdjointTransport
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism

/-! # The Drinfeld morphism on central coinduction of the unit -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

theorem centerDrinfeld_unit :
    centerDrinfeld (𝟙_ (Center C)) = (doubleDualUnit (C := C)).hom := by
  let U := 𝟙_ C
  let E := (Uᘁ : C)
  let e := unitRightDual (C := C)
  have cap : e.hom ▷ U ≫ (ρ_ U).hom = ε_ U E :=
    rightDualIso_evaluation (RightRigidCategory.rightDual U).exact exactPairingUnit
  apply (cancel_mono (λ_ ((Uᘁ : C)ᘁ : C)).inv).mp
  erw [← tensorRightHomEquiv_whiskerRight_comp_evaluation (X := E) (centerDrinfeld (𝟙_ (Center C))),
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation (X := E) doubleDualUnit.hom]
  apply congrArg
  erw [centerDrinfeld_evaluation]
  change ((λ_ E).hom ≫ (ρ_ E).inv) ≫ ε_ U E =
    (e.inv ≫ e.homᘁ) ▷ E ≫ ε_ E (Eᘁ)
  rw [comp_whiskerRight,assoc,assoc,rightAdjointMate_comp_evaluation,← cap,
    whisker_exchange_assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,id_comp]
  monoidal

variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

theorem coinduce_drinfeld :
    (coinduce a (𝟙_ (PivotalPair C))).lift.hom = (drinfeldIso (I.obj (𝟙_ C))).hom := by
  let Z := I.obj (𝟙_ C)
  let X : PivotalPair (Center C) := ⟨Z, drinfeldIso Z⟩
  have t := coinduce_iff a X (𝟙_ (PivotalPair C)) (𝟙 Z)
  have h : (image (Center.forget C) X).lift.hom = centerDrinfeld Z :=
    (forgetLift X).trans (centerDrinfeldIso_underlying Z)
  have e := t.mpr (by
    rw [h,centerDrinfeld_naturality_to_unit,centerDrinfeld_unit]
    rfl)
  rw [id_comp,CategoryTheory.Functor.map_id,comp_id] at e
  exact e

/-- Shimizu, Proposition 6.4. This applies to the underlying right
adjoint for any choice of coinduction. -/
theorem adjoint_drinfeld :
    (adjoint a).lift.hom = centerDrinfeld (I.obj (𝟙_ C)) := by
  unfold adjoint
  rw [forgetLift,coinduce_drinfeld,centerDrinfeldIso_underlying]

end CatLib.FusionCenter.PivotalPair
