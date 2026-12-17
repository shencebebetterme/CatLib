/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:31:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.RightLinearOpposite
public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory
public import CatLib.TensorCategory.Module.BimoduleCategoryEquivalence
public import CatLib.TensorCategory.Module.RelativeDeligneTarget

/-!
# Changing the target of a bimodule tensor product

A bimodule functor `T : P ⥤ Q` carries an outer-equivariant pairing `B`
to one with values `T(B(m,n))`. A linear bimodule equivalence preserves
the universal property of `M ⊠_D N`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D E M N P Q : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P] [Category* Q]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [MonoidalLeftAction C Q] [MonoidalRightAction E Q]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P] [BimoduleCategory C E Q]

namespace BalancedBifunctor.OuterActions
variable {B : BalancedBifunctor D M N P} (A : B.OuterActions C E) (T : BimoduleFunctor C E P Q)
local notation "J" => T.toFunctor
local notation "b" m:max n:max => B.toFunctor.obj (m,n)

/-- The outer structures of `B ⋙ T` use the lineators of `T` followed by
the images under `T` of the lineators of `B`. -/
def postcompose : (B.postcompose (J)).OuterActions C E := by
  letI := A.leftLinear
  letI := A.rightLinear
  refine {
    leftLinear := fun n => (ModuleFunctor.comp (C := C) (⟨B.first n⟩ : ModuleFunctor C M P)
      T.toModuleFunctor).linear
    rightLinear := fun m => ((ModuleFunctor.ofRightLinear E (B.second m)).comp T.asRight).toRightLinear
    left_naturality := ?_, right_naturality := ?_, interchange := ?_, balance_left := ?_,
    balance_right := ?_ }
  · intro X m n n' g
    change X ⊴ₗ (J).map ((B.second m).map g) ≫
        μₗ J X (b m n') ≫ (J).map (μₗ (B.first n') X m) =
      (μₗ J X (b m n) ≫ (J).map (μₗ (B.first n) X m)) ≫ (J).map ((B.second (X ⊙ₗ m)).map g)
    erw [μₗ_naturality_right_assoc, ← Functor.map_comp, A.left_naturality, Functor.map_comp,
      Category.assoc]
    rfl
  · intro m m' f n Y
    change mop Y ⊴ₗ (J).map ((B.first n).map f) ≫
        μₗ J (mop Y) (b m' n) ≫ (J).map (μᵣ (B.second m') n Y) =
      (μₗ J (mop Y) (b m n) ≫ (J).map (μᵣ (B.second m) n Y)) ≫ (J).map ((B.first (n ⊙ᵣ Y)).map f)
    erw [μₗ_naturality_right_assoc, ← Functor.map_comp, A.right_naturality, Functor.map_comp,
      Category.assoc]
    rfl
  · intro X m n Y
    change μₗ (actionRight Q Y) X ((J).obj (b m n)) ≫
        (μₗ J X (b m n) ≫ (J).map (μₗ (B.first n) X m)) ⊵ᵣ Y ≫
        μₗ J (mop Y) (b (X ⊙ₗ m) n) ≫ (J).map (μᵣ (B.second (X ⊙ₗ m)) n Y) =
      X ⊴ₗ (μₗ J (mop Y) (b m n) ≫ (J).map (μᵣ (B.second m) n Y)) ≫
        μₗ J X (b m (n ⊙ᵣ Y)) ≫ (J).map (μₗ (B.first (n ⊙ᵣ Y)) X m)
    have w := μₗ_naturality_right J (mop Y) (μₗ (B.first n) X m)
    rw [comp_actionHomLeft, Category.assoc]
    erw [reassoc_of% w, reassoc_of% T.interchange, ← (J).map_comp, ← (J).map_comp, A.interchange,
      (J).map_comp, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      μₗ_naturality_right_assoc J X (μᵣ (B.second m) n Y)]
    rfl
  · intro X m d n
    change (μₗ J X (b (m ⊙ᵣ d) n) ≫ (J).map (μₗ (B.first n) X (m ⊙ᵣ d))) ≫
        (J).map ((B.first n).map (μₗ (actionRight M d) X m)) ≫ (J).map (B.balance (X ⊙ₗ m) d n).hom =
      X ⊴ₗ (J).map (B.balance m d n).hom ≫ μₗ J X (b m (d ⊙ₗ n)) ≫
        (J).map (μₗ (B.first (d ⊙ₗ n)) X m)
    erw [Category.assoc, ← (J).map_comp, ← (J).map_comp, A.balance_left, (J).map_comp,
      μₗ_naturality_right_assoc]
  · intro m d n Y
    change (μₗ J (mop Y) (b (m ⊙ᵣ d) n) ≫ (J).map (μᵣ (B.second (m ⊙ᵣ d)) n Y)) ≫
        (J).map (B.balance m d (n ⊙ᵣ Y)).hom ≫ (J).map ((B.second m).map (μₗ (actionRight N Y) d n)) =
      mop Y ⊴ₗ (J).map (B.balance m d n).hom ≫ μₗ J (mop Y) (b m (d ⊙ₗ n)) ≫
        (J).map (μᵣ (B.second m) (d ⊙ₗ n) Y)
    erw [Category.assoc, ← (J).map_comp, ← (J).map_comp, A.balance_right, (J).map_comp,
      μₗ_naturality_right_assoc]
    rfl

end BalancedBifunctor.OuterActions

universe v u
variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
    [Linear k M] [Linear k N] [Linear k P] [Linear k Q]

/-- Postcompose a relative tensor product by any linear bimodule equivalence. -/
def BimoduleTensorProduct.ofTargetEquivalence (B : BimoduleTensorProduct.{v,u} k C D E M N P)
    (T : BimoduleCategoryEquivalence C E P Q) [T.functor.toFunctor.Linear k] :
    BimoduleTensorProduct.{v,u} k C D E M N Q := by
  let : T.functor.toFunctor.IsEquivalence := T.toEquivalence.isEquivalence_functor
  exact {
    toRelativeDeligneTensorProduct := B.toRelativeDeligneTensorProduct.ofTargetEquivalence T.functor.toFunctor
    outer := B.outer.postcompose T.functor }

end CatLib
