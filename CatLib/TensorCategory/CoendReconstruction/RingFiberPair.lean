/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:47:56 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.BialgebraInvariance
public import CatLib.TensorCategory.CoendReconstruction.BialgebraRecovery
public import CatLib.TensorCategory.Reconstruction.FiberEquivalence
public import CatLib.HopfAlgebra.ComoduleTensor.RingCategory
public import Mathlib.Algebra.Category.BialgCat.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses

/-! # Coend and forgetful functor on representatives (EGNO 5.4.1)

The universe of the field bounds the size of a skeleton, as in 1.10.1.
No finiteness hypothesis on the coalgebra or the set of simples is imposed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MatrixCoefficient
universe u

/-- A ring category with a chosen fiber functor. Objects and homs have the
same size bounds as in the category of finite-dimensional right comodules. -/
structure RingFiberPair (k : Type u) [Field k] where
  C : Type (u + 1)
  [category : Category.{u} C]
  [abelian : Abelian C]
  [linear : Linear k C]
  [small : EssentiallySmall.{u} C]
  [monoidal : MonoidalCategory C]
  [preadditive : MonoidalPreadditive C]
  [ringCategory : RingCategory k C]
  F : C ⥤ ModuleCat.{u} k
  [tensor : F.Monoidal]
  fiber : IsFiberFunctor k F

namespace RingFiberPair
attribute [instance] category abelian linear small monoidal preadditive ringCategory tensor
variable {k : Type u} [Field k]

instance : Setoid (RingFiberPair k) where
  r P Q := FiberEquivalent k P.F Q.F
  iseqv := {
    refl := fun P => FiberEquivalent.refl k P.F
    symm := FiberEquivalent.symm
    trans := FiberEquivalent.trans }

abbrev Classes (k : Type u) [Field k] := Quotient (inferInstance : Setoid (RingFiberPair k))

/-- Mathlib isomorphism classes of bialgebras, with no dimension bound. -/
abbrev BialgebraClasses (k : Type u) [Field k] :=
  Quotient (isIsomorphicSetoid (BialgCat.{u} k))

theorem finite (P : RingFiberPair k) : ∀ X, FiniteDimensional k (P.F.obj X) := P.fiber.finite

theorem coendExists (P : RingFiberPair k) : HasCoend (bifunctor P.F) := by
  let := P.fiber.linear
  let := P.fiber.preservesFiniteLimits
  let := P.F.additive_of_preserves_binary_products
  exact hasCoend P.F

attribute [local instance] coendExists finite

/-- Equation (5.9), from categories to bialgebras. -/
def coendBialgebra (P : RingFiberPair k) : BialgCat.{u} k :=
  BialgCat.of k (Coend P.F)

theorem coendBialgebra_congr {P Q : RingFiberPair k} (h : P ≈ Q) :
    IsIsomorphic P.coendBialgebra Q.coendBialgebra := by
  obtain ⟨e, _, m, i, hi⟩ := h
  exact ⟨(pushBialgEquiv P.F Q.F e i).toBialgIso⟩

/-- Equation (5.9), from bialgebras to categories. -/
def comodules (H : BialgCat.{u} k) : RingFiberPair k where
  C := FiniteRightComodule k H
  F := FiniteRightComodule.forget k H
  fiber := FiniteRightComodule.isFiberFunctor k H

/-- The coefficient isomorphism on the original bialgebra. -/
def coendComodulesIso (H : BialgCat.{u} k) : (comodules H).coendBialgebra ≅ H := by
  letI : HasCoend (bifunctor (FiniteRightComodule.forget k H)) := (comodules H).coendExists
  exact (FiniteRightComodule.coendBialgEquiv k H).toBialgIso

end RingFiberPair
end CatLib
