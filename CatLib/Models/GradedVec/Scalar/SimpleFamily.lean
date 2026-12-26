/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Vafa
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.RibbonDual
public import CatLib.TensorCategory.SimpleFamily
public import CatLib.TensorCategory.SimpleGroup.Laws
public import CatLib.TensorCategory.TwistScalar
public import CatLib.Models.GradedVec.Scalar.Ribbon
public import CatLib.TensorCategory.GaussSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! # The one-dimensional objects of `Vec_G^(ω,c)` as a family of simple objects -/

universe u v x

namespace CatLib.TensorCategory

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

section Simple

variable {k : Type u} [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Every simple object of `Vec_G^ω` is isomorphic to the one-dimensional object of exactly
one degree. -/
theorem existsUnique_iso_single_of_simple (S : VecG k ω) (hS : Simple S) :
    ∃! g, Nonempty (S ≅ single k ω g) := by
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple S
  refine ⟨S.deg i, ⟨(asIso (incl S i)).symm⟩, ?_⟩
  rintro g ⟨e⟩
  exact (single_iso_iff.1 ⟨asIso (incl S i) ≪≫ e⟩).symm

end Simple

end VecG

end CatLib.TensorCategory
