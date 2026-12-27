/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:53:13 +08:00
-/
module

public import CatLib.FusionCategory.RelativeDeligne
public import CatLib.FusionCategory.AlgebraModuleSemisimplicity

/-! # Finite semisimplicity of relative Deligne products

Over an algebraically closed field of characteristic zero, a semisimple
module presentation `M ≃ {}_A C` has separable presenting algebra. Thus
`M ⊠_C N ≃ {}_A N` is finite semisimple when both module categories are.
The separability step uses semisimplicity of the full dual, including for
decomposable module categories. See ENO, *Fusion categories and homotopy
theory*, §3, and *On fusion categories*, Theorem 2.18.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
universe u v w uN vN vD uD
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [MultifusionCategory k C]

attribute [local instance] Abelian.hasFiniteBiproducts

namespace RelativeDeligneTensorProduct
variable {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalRightAction C M]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Linear k]
  [∀ X : C, (MonoidalRightAction.actionRight M X).Linear k]
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction

/-- A finite semisimple right module category has a presentation by left
modules over a separable algebra, `M ≃ {}_A C`. -/
theorem exists_separableLeftAlgebraPresentation (ss : ∀ m : M, IsFiniteSemisimple m) :
    ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧
    ∃ F : ModuleEquivalence Cᴹᵒᵖ M (LeftActionModules C A.X), F.toFunctor.Linear k := by
  obtain ⟨A,F,h⟩ := exists_leftAlgebraPresentation (C := C) k ss
  let e := F.toFunctor.asEquivalence
  let : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨A, (LeftActionModules.separable_iff_semisimple k A).2 (isFiniteSemisimple_of_equivalence e.symm ss), F, h⟩

variable {N : Type uN} [Category.{vN} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
  [MonoidalLeftAction C N] [LinearModuleCategory C N k]
local instance (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2

/-- For finite semisimple modules on both sides of `C`, the universal
balanced product is realized by the finite semisimple category `{}_A N`. -/
theorem exists_finiteSemisimpleProduct (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n) :
    ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧ FiniteAbelianCategory k (LeftActionModules N A.X) ∧
      (∀ p : LeftActionModules N A.X, IsFiniteSemisimple p) ∧
      Nonempty (RelativeDeligneTensorProduct.{vD,uD} (C := C) (M := M) (N := N) (P := LeftActionModules N A.X) k) := by
  obtain ⟨A,sep,F,hF⟩ := exists_separableLeftAlgebraPresentation (C := C) k sM
  exact ⟨A, sep, LeftActionModules.finiteAbelian k A.X sep sN, LeftActionModules.semisimple N A.X k sep sN,
    ⟨(LeftActionModules.relativeDeligne (N := N) (A := A.X) k).ofRightEquivalence F⟩⟩

/-- The category realizing the universal balanced product is finite
semisimple. The comparison carries its simple decompositions from `{}_A N`. -/
theorem finiteSemisimple {P : Type (max uN vN)} [Category.{vN} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{vN,max uN vN} (C := C) (M := M) (N := N) (P := P) k)
    (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n) :
    FiniteAbelianCategory k P ∧ ∀ p : P, IsFiniteSemisimple p := by
  obtain ⟨A, _, fin, ss, ⟨S⟩⟩ := exists_finiteSemisimpleProduct (C := C) k sM sN
  let e := T.comparison S
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨FiniteAbelianCategory.ofLinearEquivalence k e, isFiniteSemisimple_of_equivalence e ss⟩

end RelativeDeligneTensorProduct
end CatLib
