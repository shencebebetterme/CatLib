/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:17:13 +08:00
-/
import papers.P2014_Chen_SeparableFunctorsAndMonads.Main

/-! # Unbounded derived comparison, Chen §4 -/

open CategoryTheory Limits Pretriangulated CatLib

universe w w'
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

section Monad
open MonadSeparation
variable {T : CategoryTheory.Monad C} [(T : C ⥤ C).Additive]
    [PreservesFiniteLimits (T : C ⥤ C)] [PreservesFiniteColimits (T : C ⥤ C)]
    [HasDerivedCategory.{w'} T.Algebra] (s : MonadSeparation T)
include s

-- The comparison is fully faithful even before splitting idempotents.
example : (derivedComparison T).Full ∧ (derivedComparison T).Faithful := by
  have e := (s.derived_comparison).2
  let ff := fullyFaithfulOfKaroubi _ (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    (karoubiMap (derivedComparison T)))
  exact ⟨ff.full, ff.faithful⟩

-- Use the actual transported structure and triangle functor on the target.
example [IsIdempotentComplete (DerivedCategory T.Algebra)] :
    let a := s.derivedTriangleComparison
    letI := a.zero
    letI := a.shift
    letI := a.additive
    letI := a.triangles
    letI := a.comparisonShift
    letI := a.forgetShift
    IsTriangulated (derivedMonad T).Algebra ∧
      (derivedComparison T).IsTriangulated ∧ (derivedMonad T).forget.IsTriangulated := by
  let a := s.derivedTriangleComparison
  let := a.zero
  let := a.shift
  let := a.additive
  let := a.triangles
  let := a.comparisonShift
  let := a.forgetShift
  exact ⟨a.octahedral inferInstance, a.exactComparison, ⟨fun S => (a.detects S).mpr⟩⟩

end Monad

section Action
open EquivariantObject
variable (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C]
    [HasDerivedCategory.{w'} (EquivariantObject G C)]

example (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))
    [IsIdempotentComplete (DerivedCategory (EquivariantObject G C))] :
    (derivedOrbitComparison G C).IsEquivalence :=
  (derivedOrbitTriangleComparison G C div).equivalence

end Action

#print axioms FunctorSeparation.map_distinguished_iff
#print axioms EquivariantObject.distinguished_iff_forget
#print axioms FunctorSeparation.derivedAdjunction
#print axioms FunctorSeparation.derived
#print axioms FunctorSeparation.triangleComparison
#print axioms MonadSeparation.derived_comparison
#print axioms MonadSeparation.derived_equivalence
#print axioms MonadSeparation.forget_distinguished_iff
#print axioms MonadSeparation.derivedTriangleComparison
#print axioms EquivariantObject.derived_orbit_comparison
#print axioms EquivariantObject.derivedOrbitTriangleComparison
