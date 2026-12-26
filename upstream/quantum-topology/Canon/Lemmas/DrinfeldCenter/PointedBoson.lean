/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Invertible objects of the Drinfeld centre that lie over the unit object.
-/
public import Canon.Lemmas.Center.InductionCount
public import Canon.Lemmas.DrinfeldCenter.Factorization
public import Canon.Lemmas.DrinfeldCenter.Regular
public import Canon.Lemmas.Pivotal.Cabling
public import Canon.Lemmas.SphericalCover.Simples
public import Canon.Lemmas.TensorCat.GlobalDimSpherical
public import Canon.Lemmas.TensorCat.InvertibleSimple
public import Canon.Lemmas.TensorCat.VecGForgetAction
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.RingQuot
public import CatLib.Topology.Barycentric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences

@[expose] public section
/-! # Invertible objects of the Drinfeld centre over the unit object -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- An invertible object of a fusion category is simple. -/
theorem IsInvertible.simple {X : C} (hX : IsInvertible X) : Simple X := by
  have := IsFusion.simple_unit k C
  have := hX.simple_tensor_left k (𝟙_ C)
  exact Simple.of_iso (ρ_ X).symm

end Fusion

end TensorCat
