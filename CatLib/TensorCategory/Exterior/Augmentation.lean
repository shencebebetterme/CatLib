/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:04:50 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.BraidedExt
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The unit module for an augmented algebra

Faitg, Gainutdinov and Schweigert, Corollary 3.12(2).
Restriction along the augmentation gives the tensor unit its
module structure. The calculation of its internal endomorphism
object uses no abelian hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}

variable (b : B ⟶ 𝟙_ C) [IsMonHom b]

/-- The tensor unit as a module via an augmentation. -/
def unitModule : LeftActionModules C B :=
  (restrictScalars b).obj (regular (𝟙_ C))

omit [BraidedCategory C] in
theorem unitModule_action : (unitModule b).a = b ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := rfl

theorem act_unitModule (X : C) :
    (X ⊙ₗ unitModule b).a = b ▷ (X ⊗ 𝟙_ C) ≫ (λ_ (X ⊗ 𝟙_ C)).hom := by
  change ((translate B X).obj (unitModule b)).a = _
  rw [translate_action, unitModule_action]
  change (((α_ B X (𝟙_ C)).inv ≫ (β_ B X).hom ▷ (𝟙_ C)) ≫
    (α_ X B (𝟙_ C)).hom) ≫ X ◁ (b ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) = _
  simp only [assoc, whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← braiding_naturality_left, braiding_tensorUnit_left]
  monoidal

/-- Every map to the tensor unit is automatically a module map. -/
def unitHom (X : C) : (X ⟶ 𝟙_ C) ≃ (X ⊙ₗ unitModule b ⟶ unitModule b) where
  toFun f := ⟨(ρ_ X).hom ≫ f, by
    rw [act_unitModule, unitModule_action]
    change B ◁ ((ρ_ X).hom ≫ f) ≫ b ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom =
      (b ▷ (X ⊗ 𝟙_ C) ≫ (λ_ (X ⊗ 𝟙_ C)).hom) ≫ (ρ_ X).hom ≫ f
    rw [whisker_exchange_assoc, leftUnitor_naturality, assoc]⟩
  invFun g := (ρ_ X).inv ≫ g.f
  left_inv f := (ρ_ X).inv_hom_id_assoc f
  right_inv g := Monad.Algebra.Hom.ext ((ρ_ X).hom_inv_id_assoc g.f)

def unitInternalHom : ModuleInternalHom C (unitModule b) (unitModule b) (𝟙_ C) where
  homEquiv {X} := unitHom b X
  homEquiv_comp {X Y} f g := by
    apply Monad.Algebra.Hom.ext
    change (ρ_ X).hom ≫ f ≫ g = f ▷ (𝟙_ C) ≫ (ρ_ Y).hom ≫ g
    rw [rightUnitor_naturality_assoc]

variable (A B) [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
  (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
  (L K : LeftActionModules C A) (i : ℕ)
open Bar

/-- FGS Corollary 3.12(2). -/
def augmentedExt :
    relativeExt (adjunction A B) ((product A B).obj (L,unitModule b)) k
      ((product A B).obj (K,unitModule b)) i ≃ₗ[k]
      relativeExt (leftActionMonad C A).adj L k K i :=
  productUnit A B k L K i (unitInternalHom b)

end LeftActionModules.Braided

end CatLib
