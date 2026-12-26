/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Transport of braidings and twists along tensor equivalences.
-/
public import Canon.Lemmas.CategoryTheory.MonoidalDual
public import Canon.Lemmas.TensorCat.Equivalence.Tensor
public import Canon.Lemmas.TensorCat.RibbonDual
public import Canon.Lemmas.TensorCat.TwistScalar
public import Canon.TensorCat.GaussSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # Braidings and twists pulled back along a tensor equivalence -/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u v₁ u₁ v₂ u₂

section Braiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful]

/-- A fully faithful monoidal functor to a braided category is braided for the braiding pulled
back along it. -/
@[instance_reducible]
noncomputable def braidedOfFullyFaithful :
    @Functor.Braided C _ _ (BraidedCategory.ofFullyFaithful F) D _ _ _ F :=
  letI : BraidedCategory C := BraidedCategory.ofFullyFaithful F
  { braided := fun X Y => by
      simp +instances [BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }

end Braiding

end TensorCat
