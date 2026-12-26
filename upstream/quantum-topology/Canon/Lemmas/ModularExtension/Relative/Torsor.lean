/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.FurtherTheorems.RelativeProduct.Associativity
public import Canon.Lemmas.ModularExtension.Relative.Product
public import Canon.Lemmas.ModularExtension.Relative.ProductExists
public import Canon.Lemmas.Semisimple.BiadditiveExtension
public import Mathlib
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Path
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.CategoryTheory.Bicategory.Coherence
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Bundled
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.SmallObject.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.Order.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Mathlib.Tactic.Choose

@[expose] public section
/-! # The minimal extensions over a symmetric fusion category form a group and torsors -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FurtherTheorems StandardForms.GaloisSignature

universe v u w u₁

namespace TensorCat

/-- Minimal extensions have the same class exactly when they are equivalent. -/
theorem MinimalMext.mk_eq_iff {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {E₁ E₂ : MinimalExtension B} :
    (Quot.mk _ E₁ : MinimalMext B) = Quot.mk _ E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  have h : Equivalence fun E₁ E₂ : MinimalExtension B => IsEquivalentExtension E₁.ι E₂.ι :=
    ⟨fun _ => .refl _, .symm, .trans⟩
  ⟨fun h' => h.eqvGen_iff.1 (Quot.eqvGen_exact h'), fun h' => Quot.sound h'⟩

variable {E : Type w} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {η : E ⥤ C} [η.Braided]

namespace MinimalExtension

section Facts

variable {E₁ E₁' E₃ E₃' : MinimalExtension C} {E₂ E₂' : MinimalExtension E}

/-- The relative product is well defined. -/
theorem isEquivalentExtension_product
    (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι))
    (h' : IsRelativeProduct η (𝟭 E) E₁'.ι E₂'.ι E₃'.ι (η ⋙ E₃'.ι))
    (h₁ : IsEquivalentExtension E₁.ι E₁'.ι) (h₂ : IsEquivalentExtension E₂.ι E₂'.ι) :
    IsEquivalentExtension E₃.ι E₃'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h
  exact h.isEquivalentExtension E₃'.isMinimalExtension h' h₁ h₂

/-- Division is well defined. -/
theorem isEquivalentExtension_division
    (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι))
    (h' : IsRelativeProduct η (𝟭 E) E₁'.ι E₂'.ι E₃'.ι (η ⋙ E₃'.ι))
    (h₁ : IsEquivalentExtension E₁.ι E₁'.ι) (h₃ : IsEquivalentExtension E₃.ι E₃'.ι) :
    IsEquivalentExtension E₂.ι E₂'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h
  exact h.isEquivalentExtension_right E₃.isMinimalExtension h' h₁ h₃

/-- Division is possible. -/
theorem exists_division (hη : IsBraidedFusionOver ℂ η) (E₁ E₃ : MinimalExtension C) :
    ∃ E₂ : MinimalExtension E, IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) := by
  obtain ⟨_, _, _, _, _, _, hη⟩ := hη
  exact IsRelativeProduct.exists_right hη.symm E₁.isMinimalExtension E₃.isMinimalExtension

/-- The relative product is associative. -/
theorem isEquivalentExtension_assoc {E₁ E₁₂ Z Z' : MinimalExtension C}
    {E₂ E₃ E₂₃ : MinimalExtension E}
    (h₁ : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₁₂.ι (η ⋙ E₁₂.ι))
    (h₂ : IsRelativeProduct η (𝟭 E) E₁₂.ι E₃.ι Z.ι (η ⋙ Z.ι))
    (h₃ : IsRelativeProduct (𝟭 E) (𝟭 E) E₂.ι E₃.ι E₂₃.ι (𝟭 E ⋙ E₂₃.ι))
    (h₄ : IsRelativeProduct η (𝟭 E) E₁.ι E₂₃.ι Z'.ι (η ⋙ Z'.ι)) :
    IsEquivalentExtension Z.ι Z'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h₁
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := E)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  exact FurtherTheorems.RelativeProduct.isEquivalentExtension_assoc h₁ h₂ h₃ h₄

end Facts

/-- **The relative product as a relation on classes**: some extensions in the classes `x` and `g`
have a relative product in the class `y`. -/
def productRel (η : E ⥤ C) [η.Braided] (x : MinimalMext C) (g : MinimalMext E)
    (y : MinimalMext C) : Prop :=
  ∃ (E₁ E₃ : MinimalExtension C) (E₂ : MinimalExtension E), Quot.mk _ E₁ = x ∧ Quot.mk _ E₂ = g ∧
    Quot.mk _ E₃ = y ∧ IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι)

section Rel

variable (hη : IsBraidedFusionOver ℂ η)

include hη

/-- A class of extensions of `C` and one of extensions of `E` have exactly one product. -/
theorem existsUnique_productRel (x : MinimalMext C) (g : MinimalMext E) :
    ∃! y, productRel η x g y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction g using Quot.ind with | _ E₂ => ?_
  obtain ⟨E₃, h⟩ := exists_isRelativeProduct hη E₁ E₂
  refine ⟨Quot.mk _ E₃, ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨E₁', E₃', E₂', h₁, h₂, rfl, h'⟩
  exact MinimalMext.mk_eq_iff.2 (isEquivalentExtension_product h' h (MinimalMext.mk_eq_iff.1 h₁)
    (MinimalMext.mk_eq_iff.1 h₂))

/-- Two classes of extensions of `C` have exactly one quotient. -/
theorem existsUnique_productRel_div (x y : MinimalMext C) :
    ∃! g : MinimalMext E, productRel η x g y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction y using Quot.ind with | _ E₃ => ?_
  obtain ⟨E₂, h⟩ := exists_division hη E₁ E₃
  refine ⟨Quot.mk _ E₂, ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨E₁', E₃', E₂', h₁, rfl, h₃, h'⟩
  exact MinimalMext.mk_eq_iff.2 (isEquivalentExtension_division h' h
    (MinimalMext.mk_eq_iff.1 h₁) (MinimalMext.mk_eq_iff.1 h₃))

/-- The relative product of classes is associative. -/
theorem productRel_assoc {x y z : MinimalMext C} {g h k : MinimalMext E}
    (h₁ : productRel η x g y) (h₂ : productRel η y h z) (h₃ : productRel (𝟭 E) g h k) :
    productRel η x k z := by
  have hE : IsFusion ℂ E := hη.isFusion_base
  have h0 : IsBraidedFusionOver ℂ (𝟭 E) := isBraidedFusionOver_id E
  induction x using Quot.ind with | _ E₁ => ?_
  induction g using Quot.ind with | _ E₂ => ?_
  induction h using Quot.ind with | _ E₃ => ?_
  obtain ⟨E₁₂, r₁⟩ := exists_isRelativeProduct hη E₁ E₂
  obtain ⟨Z, r₂⟩ := exists_isRelativeProduct hη E₁₂ E₃
  obtain ⟨E₂₃, r₃⟩ := exists_isRelativeProduct h0 E₂ E₃
  obtain ⟨Z', r₄⟩ := exists_isRelativeProduct hη E₁ E₂₃
  obtain rfl := (existsUnique_productRel hη _ _).unique h₁ ⟨E₁, E₁₂, E₂, rfl, rfl, rfl, r₁⟩
  obtain rfl := (existsUnique_productRel hη _ _).unique h₂ ⟨E₁₂, Z, E₃, rfl, rfl, rfl, r₂⟩
  obtain rfl := (existsUnique_productRel h0 _ _).unique h₃ ⟨E₂, E₂₃, E₃, rfl, rfl, rfl, r₃⟩
  exact ⟨E₁, Z', E₂₃, rfl, rfl,
    (MinimalMext.mk_eq_iff.2 (isEquivalentExtension_assoc r₁ r₂ r₃ r₄)).symm, r₄⟩

end Rel

end MinimalExtension

end TensorCat
