/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Bimod.Ambient
public import Canon.Lemmas.DeligneProduct.LinearLift
public import Canon.Lemmas.DrinfeldCenter.PointedBoson
public import Canon.Lemmas.DrinfeldCenter.Transport
public import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
public import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraMonoidal
public import Canon.Lemmas.ModularExtension.Mext.Equivalence
public import Canon.Lemmas.ModularExtension.Mext.SVecEmbedding
public import Canon.Lemmas.ModularExtension.Sixteen.CenterInvariant
public import Canon.Lemmas.ModularExtension.Sixteen.InvariantTransport
public import Canon.Lemmas.ModularExtension.Sixteen.ProductInvariant
public import Canon.Lemmas.Ocneanu.Weights
public import Canon.Lemmas.TensorCat.DeligneProductBox
public import Canon.Lemmas.TensorCat.LocalModule.BosonFusion
public import Canon.Lemmas.TensorCat.RankFiniteness.Transport
public import Canon.Lemmas.TensorCat.SmallModel
public import Canon.Lemmas.TensorCat.WittGroup.Products
public import Canon.Lemmas.TensorCat.WittRelation.ProductExtension
public import Canon.ModularExtension.MinimalClasses
public import Canon.ModularExtension.RelativeProduct
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
/-! # Relative products over `sVec` of minimal extensions of super vector spaces -/

universe u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits MonObj

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] {j : SVec.1 ⥤ Z} [j.Braided]

/-- Over `sVec` itself a relative product is a diagonal condensation along the fermion. -/
theorem isRelativeProductOverSVec_iff_isDiagonalCondensation_fermion [ι.Additive] [ι.Linear ℂ]
    [ι.Full] [ι.Faithful] [ι'.Additive] [ι'.Linear ℂ] [ι'.Full] [ι'.Faithful] :
    IsRelativeProductOverSVec ι ι' j ↔ IsDiagonalCondensation ι ι' j SVec.fermion := by
  have hη : mugerCenter SVec.1 = (𝟭 SVec.1).essImage := by
    rw [SVec.mugerCenter_eq_top]
    exact funext fun X => propext ⟨fun _ => ⟨X, ⟨Iso.refl _⟩⟩, fun _ => trivial⟩
  constructor
  · rintro ⟨η', _, _, _, _, _, hess, h⟩
    obtain ⟨t⟩ := SVec.nonempty_obj_fermion_iso_of_essImage_eq_essImage η' (𝟭 SVec.1)
      (hess.symm.trans hη)
    exact h.of_obj_iso t
  · intro h
    exact ⟨𝟭 SVec.1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hη, h⟩

end TensorCat
