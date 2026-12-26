/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Tannakian and super-Tannakian categories along braided equivalences, and super vector spaces as
the simplest super-Tannakian category.
-/
public import CatLib.FusionCategory.Tannakian.Symmetric
public import CatLib.TensorCategory.Pivotal.Linear
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory
public import CatLib.TensorCategory.CentralizerFunctor
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.Equivalence.Simples
public import CatLib.TensorCategory.FDRep
public import CatLib.TensorCategory.FusionRules.Laws
public import CatLib.TensorCategory.SignTwist
public import CatLib.TensorCategory.SimpleFamily
public import CatLib.TensorCategory.SimpleGroup.Laws
public import CatLib.Models.GradedVec.Scalar.SuperLine
public import CatLib.TensorCategory.Pivotal.Chosen
public import CatLib.TensorCategory.SuperVec
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # Tannakian and super-Tannakian Müger centres -/

universe w v v' u u'

open CategoryTheory MonoidalCategory CatLib.TensorCategory

namespace CatLib.TwoCategory

/-- A braided linear category is the category of representations of a finite supergroup when it is
`Rep(G, u)` for a finite group `G` and a central element `u` with `u ^ 2 = 1`. Here `u = 1` is
allowed, so that Tannakian categories are included. -/
def IsSupergroupRep (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∃ (G : Type w) (_ : Group G) (_ : Finite G) (u : G) (hu : u ∈ Subgroup.center G), u ^ 2 = 1 ∧
    ∃ (e : C ≌ FDRep k G) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : C,
      Functor.LaxMonoidal.μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
        FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫
          Functor.LaxMonoidal.μ e.functor Y X

section Invariance

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D]

variable [NeZero (2 : k)]

/-- For `u = 1` the signed flip is the flip. -/
theorem superBraiding_one {G : Type w} [Group G] (X Y : FDRep k G) :
    FDRep.superBraiding 1 (Subgroup.one_mem _) X Y = (β_ X Y).hom := by
  have hp : ∀ Z : FDRep k G, FDRep.parity 1 (Subgroup.one_mem _) Z = 𝟙 Z := fun Z =>
    Action.Hom.ext (congrArg End.asHom (map_one (Action.ρ Z)))
  rw [FDRep.superBraiding, hp, hp, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    add_sub_cancel_right, Preadditive.add_comp, Category.id_comp, ← two_smul k, smul_smul,
    inv_mul_cancel₀ (two_ne_zero (α := k)), one_smul]

end Invariance

end CatLib.TwoCategory
