/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:34:42 +08:00
-/
import papers.P2014_Chen_SeparableFunctorsAndMonads.Main

/-! # Bounded derived comparison, Chen §4 -/

open CategoryTheory Limits Pretriangulated DerivedCategory CatLib

universe w w'
variable {C : Type*} [Category* C] [Abelian C]

-- Both localizations may be chosen without extra hypotheses.
example (T : CategoryTheory.Monad C) [(T : C ⥤ C).Additive]
    [PreservesFiniteLimits (T : C ⥤ C)] [PreservesFiniteColimits (T : C ⥤ C)]
    (s : MonadSeparation T) :
    letI := HasDerivedCategory.standard C
    letI := HasDerivedCategory.standard T.Algebra
    (MonadSeparation.boundedComparison T).IsEquivalence := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard T.Algebra
  exact s.bounded_comparison.2

variable [HasDerivedCategory.{w} C]

example : IsIdempotentComplete (Bounded C) := inferInstance

section Monad
open MonadSeparation

variable {T : CategoryTheory.Monad C} [(T : C ⥤ C).Additive]
    [PreservesFiniteLimits (T : C ⥤ C)] [PreservesFiniteColimits (T : C ⥤ C)]
    [HasDerivedCategory.{w'} T.Algebra] (s : MonadSeparation T)
include s

-- Use the actual shift, distinguished triangles, detection and octahedra.
example :
    let a := s.boundedTriangleComparison
    letI := a.zero
    letI := a.shift
    letI := a.additive
    letI := a.triangles
    letI := a.comparisonShift
    letI := a.forgetShift
    IsTriangulated (boundedMonad T).Algebra ∧ (boundedComparison T).IsTriangulated ∧
      (boundedMonad T).forget.IsTriangulated ∧
      ∀ S : Triangle (boundedMonad T).Algebra,
        (boundedMonad T).forget.mapTriangle.obj S ∈ distTriang (Bounded C) ↔
          S ∈ distTriang (boundedMonad T).Algebra := by
  let a := s.boundedTriangleComparison
  let := a.zero
  let := a.shift
  let := a.additive
  let := a.triangles
  let := a.comparisonShift
  let := a.forgetShift
  exact ⟨a.octahedral inferInstance, a.exactComparison, ⟨fun S => (a.detects S).mpr⟩, a.detects⟩

end Monad

#print axioms SplitsIdempotentsAt.split_middle
#print axioms CatLib.TStructure.heart_admissible
#print axioms CatLib.TStructure.abelianHeart
#print axioms CatLib.TStructure.bounded_idempotentComplete
#print axioms BoundedDerived.adjunction
#print axioms BoundedDerived.comparison
#print axioms MonadSeparation.boundedMonadIso
#print axioms MonadSeparation.bounded_comparison
#print axioms MonadSeparation.bounded_forget_distinguished_iff
#print axioms MonadSeparation.boundedTriangleComparison

section Action
open EquivariantObject CategoricalGroupAction

attribute [local instance] boundedAction

variable (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C]
    [HasDerivedCategory.{w'} (EquivariantObject G C)]
    (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))

-- The derived action is the componentwise functor and comparison forgets
-- to the bounded derived functor of the original forgetful functor.
example (g : G) : act (Bounded C) g = BoundedDerived.map (act C g) := rfl
example : boundedEquivariantComparison G C ⋙ forget G (Bounded C) =
    BoundedDerived.map (forget G C) := rfl

include div

example : Nonempty (Bounded (EquivariantObject G C) ≌ EquivariantObject G (Bounded C)) := by
  have := bounded_equivariant_equivalence G C div
  exact ⟨(boundedEquivariantComparison G C).asEquivalence⟩

example :
    let a := boundedEquivariantTriangleComparison G C div
    letI := a.zero
    letI := a.shift
    letI := a.additive
    letI := a.triangles
    letI := a.comparisonShift
    letI := a.forgetShift
    IsTriangulated (EquivariantObject G (Bounded C)) ∧
      (boundedEquivariantComparison G C).IsTriangulated ∧
      ∀ S : Triangle (EquivariantObject G (Bounded C)),
        (forget G (Bounded C)).mapTriangle.obj S ∈ distTriang (Bounded C) ↔
          S ∈ distTriang (EquivariantObject G (Bounded C)) := by
  let a := boundedEquivariantTriangleComparison G C div
  let := a.zero
  let := a.shift
  let := a.additive
  let := a.triangles
  let := a.comparisonShift
  let := a.forgetShift
  exact ⟨a.octahedral inferInstance, a.exactComparison, a.detects⟩

end Action

#print axioms DerivedCoherence.assoc
#print axioms CategoricalGroupAction.boundedAction
#print axioms EquivariantObject.boundedEquivariantComparison
#print axioms DerivedCoherence.derivedCofanColimit
#print axioms EquivariantObject.bounded_induction_free
#print axioms bounded_bijective_nsmul
#print axioms FunctorSeparation.factor_equivalence
#print axioms EquivariantObject.bounded_equivariant_equivalence
#print axioms EquivariantObject.boundedEquivariantTriangleComparison

-- The packaged triangle equivalence uses the *pointwise* shift and
-- the induced forgetful comparison.
section
open CategoricalGroupAction EquivariantObject
attribute [local instance] boundedAction EquivariantObject.hasShift forgetCommShift
variable (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C]
    [HasDerivedCategory.{w'} (EquivariantObject G C)]
    (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))

example : (boundedEquivariantTriangleComparison G C div).shift =
    EquivariantObject.hasShift G (Bounded C) ℤ := rfl

example (X : EquivariantObject G (Bounded C)) (n : ℤ) :
    (X⟦n⟧).obj = X.obj⟦n⟧ := rfl

example : letI := pretriangulated G (Bounded C) (bounded_bijective_nsmul _ div)
    (boundedEquivariantComparison G C).IsTriangulated :=
  boundedComparison_exact G C div
end

#print axioms EquivariantObject.boundedComparison_exact
