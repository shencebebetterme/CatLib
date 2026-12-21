/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:54:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.OpenLink

/-! # The copairing turns a crossing into the inverse crossing -/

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

def insert (Y : C) : Y ⟶ A ⊗ Y :=
  (λ_ Y).inv ≫ Q k C ▷ Y ≫ (α_ A A Y).hom ≫ A ◁ a Y

theorem test_ext {W Y : C} {f g : W ⟶ A ⊗ Y}
    (e : ∀ X, test f (a X) = test g (a X)) : f = g := by
  apply (regular k C).ext_right
  intro X
  rw [proj_act,← test_iff,e]

theorem insert_proj (X Y : C) : insert k C Y ≫ π X ▷ Y = strand X Y := by
  apply (cancel_epi (λ_ Y).hom).mp
  apply (tensorRightHomEquiv _ Y (Yᘁ) _).injective
  apply (cancel_mono (α_ (X ⊗ (Xᘁ)) Y (Yᘁ)).hom).mp
  rw [strand_link,← Q_spec,proj_act k C Y]
  apply (cancel_mono (α_ (X ⊗ (Xᘁ)) Y (Yᘁ)).inv).mp
  rw [assoc,Iso.hom_inv_id,comp_id,← Equiv.eq_symm_apply, MonoidalCategory.tensorHom_def]
  simp only [assoc]
  rw [← assoc (Q k C),
    tensorRightHomEquiv_symm_naturality,← id_tensorHom (X ⊗ (Xᘁ)),tensorRightHomEquiv_tensor,
    Equiv.symm_apply_apply,id_tensorHom,insert,assoc,Iso.hom_inv_id_assoc,assoc,assoc,
    whisker_exchange,← associator_naturality_left_assoc,comp_whiskerRight,assoc]

theorem test_insert (X Y : C) : test (insert k C Y) (a X) = (β_ X Y).inv := by
  apply (tensorRightHomEquiv Y X (Xᘁ) _).injective
  apply (cancel_mono ((α_ X Y (Xᘁ)).hom ≫ X ◁ (β_ Y (Xᘁ)).hom ≫
    (α_ X (Xᘁ) Y).inv)).mp
  rw [test_spec,← proj_act,insert_proj,strand_cross]

end CatLib.AdjointEnd
