/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The embedding of super vector spaces in a super-modular category, and its fermion.
-/
public import Canon.Lemmas.CategoryTheory.ConstMonoidal
public import Canon.Lemmas.DeligneProduct.ProductFunctor
public import Canon.Lemmas.DeligneProduct.Subcategory
public import Canon.Lemmas.DrinfeldCenter.Fusion
public import Canon.Lemmas.FSymbol.OfSimples
public import Canon.Lemmas.ModularExtension.Sixteen.DiagonalBoson
public import Canon.Lemmas.TensorCat.CentralizeSum
public import Canon.Lemmas.TensorCat.DrinfeldMorphism
public import Canon.Lemmas.TensorCat.GlobalDimSpherical
public import Canon.Lemmas.TensorCat.ModularDeligneProduct
public import Canon.Lemmas.TensorCat.SplittingFamily
public import Canon.Lemmas.TensorCat.SubcategoryCentralizer
public import Canon.Lemmas.TensorCat.SubcategoryModular
public import Canon.Lemmas.TensorCat.VecG.SVecBridge
public import Canon.TensorCat.InternalHom
public import Canon.TensorCat.SlightlyDegenerate
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section
/-! # The copy of super vector spaces in a super-modular category -/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

section Embedding

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]

/-- A braided fusion category whose Müger centre is braided equivalent to super vector spaces
has a linear braided full embedding of super vector spaces with the Müger centre as essential
image. -/
theorem SVec.exists_embedding_of_isBraidedEquivalent
    (h : IsBraidedEquivalent ℂ (mugerCenter B).FullSubcategory SVec.1) :
    ∃ (η : SVec.1 ⥤ B) (_ : η.Braided), η.Additive ∧ η.Linear ℂ ∧ η.Full ∧ η.Faithful ∧
      mugerCenter B = η.essImage := by
  obtain ⟨e, hB, hA, hL⟩ := (isBraidedEquivalent_iff ℂ _ _).1 h
  let _ := inverseBraided e
  have hT := IsTensorFunctor.of_isEquivalence (k := ℂ) e.inverse
  have := hT.1
  have := hT.2.1
  refine ⟨e.inverse ⋙ (mugerCenter B).ι, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  ext X
  constructor
  · intro hX
    exact ⟨e.functor.obj ⟨X, hX⟩,
      ⟨(mugerCenter B).ι.mapIso (e.unitIso.app ⟨X, hX⟩).symm⟩⟩
  · rintro ⟨Y, ⟨i⟩⟩
    exact (mugerCenter B).prop_of_iso i (e.inverse.obj Y).property

end Embedding

end TensorCat
