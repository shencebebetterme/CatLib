/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:34:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteRelativeDeligne
public import CatLib.TensorCategory.Module.RelativeDeligneTransport
public import CatLib.TensorCategory.Module.BlockMoritaFaithful
public import CatLib.TensorCategory.Module.FaithfulAction

/-! # Nonvanishing of relative products

Over an indecomposable finite multitensor category, present the right
module by an algebra A. Nonvanishing of the right module forces A to
be nonzero. Faithfulness of the other action detects a nonzero free
A-module, without any semisimplicity assumptions.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] LeftActionModules.rightAction monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe v u w z

private theorem zero_of_module {k : Type*} [Field k] {C : Type*} [Category* C]
    [FiniteMultitensorCategory k C] {A : C} [MonObj A]
    (hA : IsZero A) (X : LeftActionModules C A) : IsZero X := by
  let : IsSplitEpi X.a := IsSplitEpi.mk' ⟨(leftActionMonad C A).η.app X.A, X.unit⟩
  have h : IsZero X.A := IsZero.of_epi X.a ((tensorRight X.A).map_isZero hA)
  exact (IsZero.iff_id_eq_zero X).mpr (Monad.Algebra.Hom.ext (h.eq_of_src _ _))

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] {P : Type (max v z)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max v z} (C := C) (M := M) (N := N) (P := P) k)

include T in
/-- If both factors are nonzero, their relative tensor product over an
indecomposable finite multitensor category is nonzero. -/
theorem exists_nonzero (hc : IsIndecomposableMultitensorCategory C)
    (m : M) (hm : ¬ IsZero m) (n : N) (hn : ¬ IsZero n) :
    ∃ p : P, ¬ IsZero p := by
  obtain ⟨A, F, hF⟩ := exists_finite_leftAlgebraPresentation (C := C) (M := M) k
  have hA : ¬ IsZero A.X := by
    intro h
    let e := F.toFunctor.asEquivalence
    let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
    exact hm ((e.inverse.map_isZero (zero_of_module h (e.functor.obj m))).of_iso (e.unitIso.app m))
  obtain ⟨s, hs⟩ := (isFaithfulModuleCategory_iff_nonzero_action k).mp (hc.faithful k n hn) A.X hA
  let (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2
  let S := (LeftActionModules.relativeDeligne (N := N) (A := A.X) k).ofRightEquivalence F
  let e := T.comparison S
  let Y := (leftActionMonad N A.X).free.obj s
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨e.inverse.obj Y, fun h => hs ?_⟩
  have hY := (e.functor.map_isZero h).of_iso (e.counitIso.app Y).symm
  exact (leftActionMonad N A.X).forget.map_isZero hY

end CatLib.RelativeDeligneTensorProduct
