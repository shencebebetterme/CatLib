/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:13:57 +08:00
-/
import CatLib.FusionCategory.Finiteness.MultifusionRealizations

open CategoryTheory CatLib

#check BlockMorita.orthogonalTensorIso
#check BlockMorita.orthogonalSumMonoidal
#check BlockMorita.exists_smaller_blocks
#check BlockMorita.finite_multifusion_of_bounds
#check Categorification.finite_multifusion_family

example {k I : Type} [Field k] [IsAlgClosed k] [CharZero k] [Finite I]
    {R : Type*} [Ring R] {B : BasedRingData I R} {J : Type*} {C : J → Type*}
    [∀ j, Category.{0} (C j)] [∀ j, MultifusionCategory k (C j)]
    (Q : ∀ j, Categorification B k (C j)) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j,
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  Categorification.finite_multifusion_family Q

example {I : Type} [Finite I] {R : Type*} [Ring R] (B : BasedRingData I R) (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (Categorification.multifusionRealizationSetoid B k)) :=
  Categorification.finite_multifusion_categorifications B k

#print axioms Categorification.finite_multifusion_categorifications
#print axioms BlockMorita.orthogonalSumMonoidal
#print axioms BlockMorita.exists_smaller_blocks
#print axioms BlockMorita.finite_multifusion_of_bounds
#print axioms Categorification.finite_multifusion_family
