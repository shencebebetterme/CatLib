/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import CatLib.TensorCategory.QuantumDimension
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.Ribbon.Balanced
public import CatLib.FusionCategory.Unitarity.Linear.Comparison
public import CatLib.FusionCategory.ModularExtension.Mext.ProductSide
public import CatLib.FusionCategory.ModularExtension
public import CatLib.Modular.TwistCriterion
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import CatLib.Topology.Barycentric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Small.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences

@[expose] public section
open CatLib
/-! # Super-modular categories and modular extensions in the two parts of the library -/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

section SuperModularAbelian

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B]
  [AdmitsFusion ℂ B] [DaggerCategory B] [DaggerLinear B] [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- A super-modular category in the sense of `CatLib.TensorCategory.IsSuperModular` is one in the sense of
`CatLib.FusionCategory.IsSuperModular`, for the ribbon category of its ribbon structure. -/
theorem IsSuperModular.toUnitarySuperModular (h : IsSuperModular B θ) :
    letI := RibbonStructure.ofTwist θ h.1.2
    CatLib.FusionCategory.IsSuperModular B := by
  let _ := RibbonStructure.ofTwist θ h.1.2
  refine ⟨@AdmitsFusion.laws ℂ _ B _ _ _ _ inferInstance inferInstance, IsUnitaryBraidedFusion.isUnitary B, fun X hX => ?_, ?_⟩
  · obtain ⟨r, hr, hd⟩ := h.2.1 X hX
    refine ⟨r, hr, ?_⟩
    rw [ChosenRibbon.dim_eq_ribbonDim X, ← hd]
    exact (endScalar_smul_id_eq (AdmitsTensor.unit_scalars (k := ℂ) (C := B)) (ribbonDim θ X)).symm
  · obtain ⟨δ, hδ, hβ, ⟨e⟩, hall⟩ := h.exists_simple_fermion
    have : Simple (𝟙_ B) := AdmitsTensor.simple_unit ℂ B
    exact ⟨δ, ⟨CatLib.IsTensorInvertible.simple ⟨_, ⟨e⟩, ⟨e⟩⟩, ⟨e⟩, hβ⟩, hδ, hall⟩

end SuperModularAbelian

end CatLib.TensorCategory
