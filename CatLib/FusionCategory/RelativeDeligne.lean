/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:51:42 +08:00
-/
module

public import CatLib.FusionCategory.ReverseTensor
public import CatLib.TensorCategory.Module.MultifusionSandwichFunctor
public import CatLib.TensorCategory.Module.ReverseAlgebraModules
public import CatLib.TensorCategory.Module.RelativeDeligneTransport
public import CatLib.TensorCategory.Module.RelativeDeligneAlgebra
public import CatLib.TensorCategory.Module.FiniteRelativeDeligne

/-! # Relative Deligne products over a multifusion category

Every finite semisimple right module category `M` has a presentation
`M ≃ {}_A C`. Its relative product with `N` is realized by left
`A`-modules in `N`, with balanced exterior functor induced by the action.
See Douglas–Schommer-Pries–Snyder, *The balanced tensor product of module
categories*, §3, and EGNO, *Tensor Categories*, §7.10.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
universe v u w vD uD
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [MultifusionCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalRightAction C M]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Linear k]
  [∀ X : C, (MonoidalRightAction.actionRight M X).Linear k]
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction
  MultifusionCategory.reverseTensor

/-- For a right action of a multifusion category, linearity in both
variables gives the exact linear module structure for the reversed tensor. -/
theorem rightLinear_of_multifusion : LinearModuleCategory Cᴹᵒᵖ M k := by
  let := MultifusionCategory.reverseTensor k C
  let (X : Cᴹᵒᵖ) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let (m : M) : (actionRight Cᴹᵒᵖ m).Additive :=
    inferInstanceAs (unmopFunctor C ⋙ MonoidalRightAction.actionLeft C m).Additive
  let (m : M) : (actionRight Cᴹᵒᵖ m).Linear k :=
    inferInstanceAs ((unmopFunctor C ⋙ MonoidalRightAction.actionLeft C m).Linear k)
  let (X : Cᴹᵒᵖ) : PreservesFiniteLimits (actionLeft M X) := (actionLeft_exact X).1
  exact {
    additive_left X := Functor.additive_of_preserves_binary_products _
    linear_left X := inferInstanceAs ((MonoidalRightAction.actionRight M X.unmop).Linear k)
    linear_right m := inferInstance
    leftExact_right m := (exact_of_all_projective _).1
    rightExact_right m := (exact_of_all_projective _).2 }

/-- A finite semisimple right module over a multifusion category admits a linear
module equivalence `M ≃ {}_A C` for an internal algebra `A`. -/
theorem exists_leftAlgebraPresentation (_ss : ∀ m : M, IsFiniteSemisimple m) :
    ∃ A : Mon C, ∃ F : ModuleEquivalence Cᴹᵒᵖ M (LeftActionModules C A.X), F.toFunctor.Linear k := by
  let := MultifusionCategory.reverseTensor k C
  let := rightLinear_of_multifusion (M := M) (C := C) k
  exact exists_finite_leftAlgebraPresentation (C := C) k

variable {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [LinearModuleCategory C N k]

local instance (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2

/-- For a finite semisimple right module category and a linear left module
category, there is an algebra `A` for which `{}_A N` represents `M ⊠_C N`
on functors and on balanced natural transformations. -/
theorem exists_of_finiteSemisimple (ss : ∀ m : M, IsFiniteSemisimple m) :
    ∃ A : Mon C, Nonempty (RelativeDeligneTensorProduct.{vD,uD} (C := C) (M := M) (N := N)
      (P := LeftActionModules N A.X) k) := by
  obtain ⟨A, F, hF⟩ := exists_leftAlgebraPresentation (C := C) k ss
  exact ⟨A, ⟨(LeftActionModules.relativeDeligne (N := N) (A := A.X) k).ofRightEquivalence F⟩⟩

end CatLib.RelativeDeligneTensorProduct
