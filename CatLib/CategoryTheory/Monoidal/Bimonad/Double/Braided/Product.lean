/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:04:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Right

/-! # Multiplication on the universal coaction -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
open Centralizer Bimonad
variable {T : Monad C} [BraidedCategory C]
variable [IsBimonad T] [RightRigidCategory C] (P : Centralizer T.toFunctor)
local notation "H" => Universal.obj (P (𝟙_ C))
open Functor.OplaxMonoidal

theorem right_product :
    (rightRepresentation P).i.hom.app H ≫ (coendBialgebra P).toMonObj.mul =
      P.mul (𝟙_ C) :=
  @Augmented.u_product C _ (tensorReversal C)
    (mirror P).flip ((mirror P).flip_regular (mirror_regular P) (mirror_crossing P))

theorem coend_unit :
    (coendBialgebra P).toMonObj.one =
      (atUnit P).part.app (𝟙_ C) ≫ η T.toFunctor ▷ H ≫ (λ_ H).hom := by
  change (ρ_ (𝟙_ C)).inv ≫ _ ≫ _ ≫ _ =
    ((λ_ (𝟙_ C)).inv ≫ _) ≫ _ ≫ _
  rw [unitors_inv_equal,assoc]
  rfl

theorem crossing (Y : C) :
    P.crossing (𝟙_ C) Y =
      H ◁ (atUnit P).part.app Y ≫ (α_ H (T.obj Y) H).inv ≫
        (β_ H (T.obj Y)).hom ▷ H ≫ (α_ _ _ _).hom ≫
        T.obj Y ◁ (coendBialgebra P).toMonObj.mul := by
  erw [← P.mul_spec,← right_product,whiskerLeft_comp,← assoc,right_formula]
  simp only [assoc]

theorem coend_mul (X Y : C) :
    (atUnit P).part.app X ▷ Y ≫ (α_ (T.obj X) H Y).hom ≫
      T.obj X ◁ (H ◁ (atUnit P).part.app Y ≫ (α_ H (T.obj Y) H).inv ≫
        (β_ H (T.obj Y)).hom ▷ H ≫ (α_ _ _ _).hom ≫
        T.obj Y ◁ (coendBialgebra P).toMonObj.mul) ≫ (α_ _ _ _).inv =
    (atUnit P).part.app (X ⊗ Y) ≫ δ T.toFunctor X Y ▷ H := by
  have e (A : C) : (atUnit P).part.app A = (λ_ A).inv ≫ (P (𝟙_ C)).part.app A := rfl
  erw [← crossing,e,e,comp_whiskerRight,assoc,P.cross_assoc,Centralizer.split]
  monoidal

end Braided
end CatLib.HopfDouble
