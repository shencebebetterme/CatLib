/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.TensorCategory.Grothendieck.SimpleClassBasis
public import CatLib.TensorCategory.FPdimValues
public import CatLib.TensorCategory.InternalHom
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

@[expose] public section
open CatLib
/-! # The two Frobenius–Perron dimensions agree in a fusion category -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

namespace CatLib.TensorCategory

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]

/-- In a fusion category over an algebraically closed field, the Frobenius–Perron dimension
of an object `W` is the sum over the classes `a` of simple objects of
`dim Hom(a, W) * FPdim a`. -/
theorem FPdim_eq_sum_finrank_mul [Fintype (SimpleClass C)] (W : C) :
    FPdim W = ∑ a : SimpleClass C, (finrank k (a.rep ⟶ W) : ℝ) * FPdim a.rep := by
  obtain ⟨χ, hχ⟩ := FrobeniusPerron.exists_ringHom_eq_FPdim k (C := C)
  rw [← hχ W, GrothendieckRing.mk_eq_sum_finrank_smul k W, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, hχ, zsmul_eq_mul, Int.cast_natCast]

end Fusion

end CatLib.TensorCategory
