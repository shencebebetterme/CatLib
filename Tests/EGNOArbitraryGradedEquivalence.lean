/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:26:03 +08:00
-/
import CatLib.CategoryTheory.Semisimple.GradedEquivalence

open CategoryTheory CatLib

universe u
variable {k I : Type u} [Field k] {C : Type*} [Category.{u} C] [Abelian C] [Linear k C]
  (e : I ≃ SimpleClass C) (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X)

include split ss in
example : LocallyFinite k C := LocallyFinite.of_split_semisimple k split ss

include e split ss in
example : ∃ E : C ≌ GradedVec k I, E.functor.Linear k ∧
    ∀ i, Nonempty (E.functor.obj (e i).rep ≅ GradedVec.line k i) := by
  let := LocallyFinite.of_split_semisimple k split ss
  exact ⟨SimpleClass.gradedEquivalence e split ss,
    inferInstanceAs ((SimpleClass.multiplicities e).Linear k),
    fun i => ⟨SimpleClass.multiplicitiesRepIso e split i⟩⟩

example [LocallyFinite k C] (X : C) :
    {i : I | Nontrivial ((e i).rep ⟶ X)}.Finite :=
  SimpleClass.finite_multiplicity_support (k := k) e X

-- The labels here are the integers. No finite instance is supplied.
noncomputable example (K : Type) [Field K] [IsAlgClosed K] :
    GradedVec K ℤ ≌ GradedVec K ℤ :=
  SimpleClass.gradedEquivalence (GradedVec.simpleClassEquiv K)
    (split_of_isAlgClosed _ K) (GradedVec.semisimple K)

#print axioms LocallyFinite.of_split_semisimple
#print axioms SimpleClass.finite_multiplicity_support
#print axioms SimpleClass.multiplicities
#print axioms SimpleClass.multiplicitiesRepIso
#print axioms SimpleClass.multiplicities_bijective
#print axioms SimpleClass.gradedEquivalence
