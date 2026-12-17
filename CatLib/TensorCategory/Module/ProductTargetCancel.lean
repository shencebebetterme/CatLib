/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:37:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleProductComparison

/-! # Cancelling a change of target for a bimodule product

The two ways of postcomposing a balanced pairing by consecutive
bimodule functors have the same lineators. In particular, the counit
`J(J⁻¹(x)) ≅ x` identifies the twice transported pairing with the
original one, compatibly with the two outer actions and the balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v

variable {C D E M N P Q : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P] [Category* Q]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [MonoidalLeftAction C Q] [MonoidalRightAction E Q]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P] [BimoduleCategory C E Q]

namespace BalancedBifunctor
variable {R : Type*} [Category* R] [MonoidalLeftAction C R] [MonoidalRightAction E R]
    [BimoduleCategory C E R] {B : BalancedBifunctor D M N P} (b : B.OuterActions C E)
    (J : BimoduleFunctor C E P Q) (K : BimoduleFunctor C E Q R)
local notation "x" m:max n:max => B.toFunctor.obj (m,n)
local notation "T" => J.toFunctor
local notation "U" => K.toFunctor

/-- Successive postcomposition has the lineators of postcomposition
by the composite `J ⋙ K`. -/
theorem isLinearIso_postcompose_comp :
    IsLinearIso ((b.postcompose J).postcompose K) (b.postcompose (J.comp K)) (Iso.refl _) := by
  constructor
  · intro A m n
    change (μₗ U A ((T).obj (x m n)) ≫ (U).map (μₗ T A (x m n) ≫
        (T).map (b.leftIso A m n).hom)) ≫ 𝟙 _ =
      A ⊴ₗ 𝟙 _ ≫ (μₗ U A ((T).obj (x m n)) ≫ (U).map (μₗ T A (x m n))) ≫
        (U).map ((T).map (b.leftIso A m n).hom)
    erw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      (U).map_comp, Category.assoc]
  · intro A m n
    change (μₗ U (mop A) ((T).obj (x m n)) ≫ (U).map (μₗ T (mop A) (x m n) ≫
        (T).map (b.rightIso m n A).hom)) ≫ 𝟙 _ =
      𝟙 _ ⊵ᵣ A ≫ (μₗ U (mop A) ((T).obj (x m n)) ≫ (U).map (μₗ T (mop A) (x m n))) ≫
        (U).map ((T).map (b.rightIso m n A).hom)
    erw [Category.comp_id, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      (U).map_comp, Category.assoc]

end BalancedBifunctor

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
    [Linear k M] [Linear k N] [Linear k P] [Linear k Q]
    (T : BimoduleTensorProduct.{v,u} k C D E M N P)
    (J : BimoduleCategoryEquivalence C E Q P)
    [J.functor.toFunctor.Linear k] [J.symm.functor.toFunctor.Linear k]

/-- Changing the target along `J⁻¹` and back along `J` preserves the pairing
up to a balanced isomorphism compatible with both outer actions. -/
theorem ofTargetEquivalence_symm_cancel :
    ((T.ofTargetEquivalence J.symm).ofTargetEquivalence J).IsEquivalent T :=
  ⟨_, (BalancedBifunctor.isLinearIso_postcompose_comp T.outer J.inverse J.functor).trans
    (BalancedBifunctor.isLinearIso_of_trivialization T.outer J.counitIso.symm).symm⟩

end BimoduleTensorProduct
end CatLib
