/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:38:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Realization

/-! # Recovering the map of underlying objects at the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Functor.OplaxMonoidal

namespace Augmented.Hom
variable {A B : Augmented C} (f : A ⟶ B)

@[reassoc] theorem u (X : C) : f.f.app X ≫ (B.a.u X).f =
    (A.a.u X).f ≫ f.f.app (𝟙_ C) ▷ X := by
  change f.f.app X ≫ B.T.map (λ_ X).inv ≫ δ B.T.toFunctor (𝟙_ C) X ≫ B.T.obj (𝟙_ C) ◁ B.a.e.app X =
    (A.T.map (λ_ X).inv ≫ δ A.T.toFunctor (𝟙_ C) X ≫ A.T.obj (𝟙_ C) ◁ A.a.e.app X) ≫
      f.f.app (𝟙_ C) ▷ X
  erw [← f.f.toNatTrans.naturality_assoc,f.tensor_assoc,tensorHom_comp_whiskerLeft,
    f.augment,assoc,assoc,MonoidalCategory.tensorHom_def']
  rfl

@[reassoc] theorem v (X : C) : f.f.app X ≫ (B.a.v X).f =
    (A.a.v X).f ≫ X ◁ f.f.app (𝟙_ C) := by
  change f.f.app X ≫ B.T.map (ρ_ X).inv ≫ δ B.T.toFunctor X (𝟙_ C) ≫ B.a.e.app X ▷ B.T.obj (𝟙_ C) =
    (A.T.map (ρ_ X).inv ≫ δ A.T.toFunctor X (𝟙_ C) ≫ A.a.e.app X ▷ A.T.obj (𝟙_ C)) ≫
      X ◁ f.f.app (𝟙_ C)
  erw [← f.f.toNatTrans.naturality_assoc,f.tensor_assoc,tensorHom_comp_whiskerRight,
    f.augment,assoc,assoc,MonoidalCategory.tensorHom_def]
  rfl

end Augmented.Hom

namespace CentralBialg
variable {A B : CentralBialg C} (f : A.realize ⟶ B.realize)

def atUnit : A.X ⟶ B.X :=
  (ρ_ A.X).inv ≫ f.f.app (𝟙_ C) ≫ (ρ_ B.X).hom

theorem determined (X : C) : f.f.app X = atUnit f ▷ X := by
  have e := Augmented.Hom.u f X
  let := A.data.bimonad
  let := B.data.bimonad
  change f.f.app X ≫ (B.data.augmentation.u X).f =
    (A.data.augmentation.u X).f ≫ f.f.app (𝟙_ C) ▷ X at e
  erw [B.data.u_f,A.data.u_f] at e
  unfold atUnit
  erw [comp_whiskerRight,comp_whiskerRight,← assoc,← e,assoc,← comp_whiskerRight,
    Iso.inv_hom_id,id_whiskerRight,comp_id]

theorem atUnit_slide (X : C) :
    atUnit f ▷ X ≫ B.data.s X = A.data.s X ≫ X ◁ atUnit f := by
  have e := Augmented.Hom.v f X
  let := A.data.bimonad
  let := B.data.bimonad
  change f.f.app X ≫ (B.data.augmentation.v X).f =
    (A.data.augmentation.v X).f ≫ X ◁ f.f.app (𝟙_ C) at e
  erw [B.data.v_f,A.data.v_f,determined f X,assoc,← whiskerLeft_comp] at e
  apply (cancel_mono (X ◁ (ρ_ B.X).inv)).mp
  erw [assoc,e,assoc,← whiskerLeft_comp,atUnit,assoc,assoc,Iso.hom_inv_id,comp_id]

end CentralBialg
end CatLib.Bimonad
