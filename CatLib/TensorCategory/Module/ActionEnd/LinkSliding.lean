/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:56:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.LinkAction

/-! # Sliding a strand past the universal monodromy -/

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

theorem tensor_test_ext {W M Y : C} {f g : W ⟶ M ⊗ (A ⊗ Y)}
    (e : ∀ X, f ▷ X ≫ (α_ _ _ _).hom ≫ M ◁ test (𝟙 (A ⊗ Y)) (a X) =
      g ▷ X ≫ (α_ _ _ _).hom ≫ M ◁ test (𝟙 (A ⊗ Y)) (a X)) : f = g := by
  apply (tensorLeftHomEquiv _ M (Mᘁ) _).symm.injective
  apply test_ext k C
  intro X
  have h := e X
  have aux (j : W ⟶ M ⊗ (A ⊗ Y)) :
      (tensorLeftHomEquiv _ M (Mᘁ) _).symm
        (j ▷ X ≫ (α_ _ _ _).hom ≫ M ◁ test (𝟙 (A ⊗ Y)) (a X)) =
        (α_ _ _ _).inv ≫ test ((tensorLeftHomEquiv _ M (Mᘁ) _).symm j) (a X) := by
    rw [← assoc,← tensorHom_id j]
    generalize d : test (𝟙 (A ⊗ Y)) (a X) = t
    rw [show ∀ {R D : C} (u : W ⊗ X ⟶ M ⊗ R) (v : R ⟶ D),
      (tensorLeftHomEquiv _ M (Mᘁ) _).symm (u ≫ M ◁ v) =
      (tensorLeftHomEquiv _ M (Mᘁ) _).symm u ≫ v from fun u v => by
        apply (tensorLeftHomEquiv _ M (Mᘁ) _).injective
        rw [Equiv.apply_symm_apply,tensorLeftHomEquiv_naturality,Equiv.apply_symm_apply],
      tensorLeftHomEquiv_tensor,tensorHom_id,assoc,← d]
    simp only [test,id_whiskerRight,id_comp]
  have u := congrArg (tensorLeftHomEquiv _ M (Mᘁ) _).symm h
  rwa [aux,aux,cancel_epi] at u

theorem insert_slide (Y M : C) :
    p Y ▷ M ≫ (α_ A Y M).hom ≫ A ◁ (β_ Y M).hom ≫
      (α_ A M Y).inv ≫ (b M).hom ▷ Y ≫ (α_ M A Y).hom =
      (β_ M Y).inv ≫ M ◁ p Y := by
  apply tensor_test_ext k C
  intro X
  calc
    _ = (α_ Y M X).hom ≫ p Y ▷ (M ⊗ X) ≫ (α_ _ _ _).hom ≫ A ◁ ((α_ _ _ _).inv ≫
        (β_ Y M).hom ▷ X ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (b M).hom ▷ (Y ⊗ X) ≫ (M ⊗ A) ◁ (β_ Y X).hom ≫ (α_ _ _ _).hom ≫
        M ◁ ((α_ _ _ _).inv ≫ a X ▷ Y) := by
      simp only [test,id_whiskerRight,id_comp]
      monoidal
    _ = (α_ Y M X).hom ≫ test (p Y) (a (M ⊗ X)) ≫ (α_ _ _ _).hom := by
      rw [← whisker_exchange_assoc]
      simp only [test,braiding_tensor_right_hom,act_tensor]
      monoidal
    _ = (β_ M Y).inv ▷ X ≫ (α_ _ _ _).hom ≫ M ◁ test (p Y) (a X) := by
      rw [test_insert,test_insert,braiding_tensor_left_inv]
      simp
    _ = _ := by
      simp only [test,id_whiskerRight,id_comp]
      monoidal

end CatLib.AdjointEnd
