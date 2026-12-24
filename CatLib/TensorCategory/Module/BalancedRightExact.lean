/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:39:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionFirstRightExact
public import CatLib.TensorCategory.Module.RelativeDeligneExact

/-! # Balanced products of right exact actions

Douglas, Schommer-Pries and Snyder, Corollary 2.26 and Theorem 3.3.
For a bilinear action, only the orbit functors need be assumed right exact.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
universe v u w z vD uD

/-- Rigidity makes a right exact bilinear action exact in both variables. -/
theorem LinearModuleCategory.ofRightExact
    (C M k : Type*) [Field k] [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [LocallyFinite k M] [MonoidalLeftAction C M]
    [∀ X : C, (actionLeft M X).Linear k] [∀ m : M, (actionRight C m).Linear k]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)] :
    LinearModuleCategory C M k where
  additive_left X := by
    let := (actionLeft_exact (M := M) X).1
    exact Functor.additive_of_preserves_binary_products _
  linear_left _ := inferInstance
  linear_right _ := inferInstance
  leftExact_right m := actionRight_preservesFiniteLimits k m
  rightExact_right _ := inferInstance

namespace RelativeDeligneTensorProduct

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalRightAction C M] [∀ X : Cᴹᵒᵖ, (actionLeft M X).Linear k]
  [∀ m : M, (actionRight Cᴹᵒᵖ m).Linear k]
  [∀ m : M, PreservesFiniteColimits (actionRight Cᴹᵒᵖ m)]
  {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
  [MonoidalLeftAction C N] [∀ X : C, (actionLeft N X).Linear k]
  [∀ n : N, (actionRight C n).Linear k] [∀ n : N, PreservesFiniteColimits (actionRight C n)]

/-- Theorem 3.3 (1)–(2) for right exact orbit functors over an arbitrary field. -/
theorem exists_finite_bimoduleModel_of_rightExact :
    ∃ A B : Mon C, FiniteAbelianCategory k (LeftActionModules (RightModules B.X) A.X) ∧
      Nonempty (RelativeDeligneTensorProduct.{vD,uD} (C := C) (M := M) (N := N)
        (P := LeftActionModules (RightModules B.X) A.X) k) := by
  let := LinearModuleCategory.ofRightExact Cᴹᵒᵖ M k
  let := LinearModuleCategory.ofRightExact C N k
  exact exists_finite_bimoduleModel k

variable {k} {P : Type (max v z)} [Category.{v} P] [Abelian P] [Linear k P]
  (T : RelativeDeligneTensorProduct.{v,max v z} (C := C) (M := M) (N := N) (P := P) k)

/-- Theorem 3.3 (3). The right exact universal pairing also preserves
finite limits separately under the original right exactness assumptions. -/
theorem exterior_biexact_of_rightExact :
    (∀ n, PreservesFiniteLimits (T.tensor.obj.first n)) ∧
      ∀ m, PreservesFiniteLimits (T.tensor.obj.second m) := by
  let := LinearModuleCategory.ofRightExact Cᴹᵒᵖ M k
  let := LinearModuleCategory.ofRightExact C N k
  exact T.exterior_biexact

end RelativeDeligneTensorProduct
end CatLib
