/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:28:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ModularIntegral

/-! # Coproduct on individual projections

The displayed formula is the transpose of Shimizu, Non-degeneracy
conditions for braided finite tensor categories, (3.2). The dual of the
tensor product is taken in the reversed order.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

open scoped MonoidalCategory

def tensorProj (X Y : C) : A ⟶ (X ⊗ Y) ⊗ ((Yᘁ) ⊗ (Xᘁ)) :=
  tensorRightHomEquiv A (X ⊗ Y) ((Yᘁ) ⊗ (Xᘁ)) _ (a (X ⊗ Y))

omit [BraidedCategory C] in
theorem tensorProj_slide (X Y : C) :
    tensorProj k C X Y =
      tensorRightHomEquiv A X (Xᘁ) _ (b X).hom ≫
        (X ◁ π Y ≫ (α_ _ _ _).inv) ▷ (Xᘁ) ≫ (α_ _ _ _).hom := by
  unfold tensorProj
  rw [act_tensor,proj_act]
  simp only [tensorRightHomEquiv,Equiv.coe_fn_mk,ExactPairing.tensor_coevaluation]
  calc
    _ = (ρ_ A).inv ≫ A ◁ η_ X (Xᘁ) ≫ (α_ _ _ _).inv ≫
        ((ρ_ _).inv ≫ (A ⊗ X) ◁ η_ Y (Yᘁ) ≫ (b X).hom ▷ (Y ⊗ (Yᘁ)) ≫
          (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).inv ≫ a Y ▷ (Yᘁ)) ≫
          (α_ _ _ _).inv) ▷ (Xᘁ) ≫ (α_ _ _ _).hom := by monoidal
    _ = _ := by
      rw [whisker_exchange_assoc,← rightUnitor_inv_naturality_assoc]
      monoidal

theorem coproduct_pair (X Y : C) :
    coproduct k C ≫ (π X ⊗ₘ π Y) =
      tensorProj k C X Y ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ (Xᘁ) ≫
        (α_ _ _ _).hom ≫ X ◁ (β_ (Y ⊗ (Yᘁ)) (Xᘁ)).hom ≫ (α_ _ _ _).inv := by
  rw [MonoidalCategory.tensorHom_def,← assoc,coproduct_proj,splitAt,tensorProj_slide]
  simp only [assoc,comp_whiskerRight,Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc (α_ X Y (Yᘁ)).inv]
  rw [Iso.inv_hom_id,id_whiskerRight,id_comp,← associator_inv_naturality_right,
    associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc,braiding_naturality_left]

end CatLib.AdjointEnd
