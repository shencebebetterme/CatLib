/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Bimodule.Ambient
public import CatLib.CategoryTheory.Abelian.DeligneProduct.LinearLift
public import CatLib.TensorCategory.Center.PointedBoson
public import CatLib.TensorCategory.Center.Transport
public import CatLib.FusionCategory.ModularExtension.Mext.CanonicalAlgebraHom
public import CatLib.FusionCategory.ModularExtension.Mext.CanonicalAlgebraMonoidal
public import CatLib.FusionCategory.ModularExtension.Mext.Equivalence
public import CatLib.FusionCategory.ModularExtension.Mext.SVecEmbedding
public import CatLib.FusionCategory.ModularExtension.Sixteen.CenterInvariant
public import CatLib.FusionCategory.ModularExtension.Sixteen.InvariantTransport
public import CatLib.FusionCategory.ModularExtension.Sixteen.ProductInvariant
public import CatLib.FusionCategory.Deformation.Weights
public import CatLib.TensorCategory.DeligneProductBox
public import CatLib.TensorCategory.LocalModule.BosonFusion
public import CatLib.TensorCategory.RankFiniteness.Transport
public import CatLib.TensorCategory.SmallModel.Laws
public import CatLib.FusionCategory.Witt.Products
public import CatLib.TensorCategory.WittRelation.ProductExtension
public import CatLib.FusionCategory.ModularExtension.MinimalClasses
public import CatLib.FusionCategory.ModularExtension.RelativeProduct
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

namespace CatLib.TensorCategory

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

end CatLib.TensorCategory
