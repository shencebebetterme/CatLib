/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The global dimension of the Müger centre of a braided fusion category.
-/
public import Canon.Lemmas.Pivotal.BraidedMate
public import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
public import Canon.Lemmas.TensorCat.Equivalence.Tensor
public import Canon.Lemmas.TensorCat.Equivalence.Trace
public import Canon.Lemmas.TensorCat.FusionSubcategory
public import Canon.Lemmas.TensorCat.GlobalDimSpherical
public import Canon.Lemmas.TensorCat.MugerCenterSimple
public import Canon.Lemmas.TensorCat.SubcategoryCentralizer
public import Canon.TensorCat.Centralizer.Subcategory
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.FinGroupCharZero

@[expose] public section
/-! # The global dimension of the Müger centre -/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- The Müger centre of a braided fusion category over an algebraically closed field is a
fusion category. -/
theorem isFusion_mugerCenter : IsFusion k (mugerCenter C).FullSubcategory := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  exact IsThickMonoidal.isFusion_fullSubcategory k (mugerCenter C)

variable [RightRigidCategory C]

end TensorCat
