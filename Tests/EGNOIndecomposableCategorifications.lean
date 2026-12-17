/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:03:14 +08:00
-/
import CatLib.FusionCategory.Finiteness.IndecomposableCategorifications

open CategoryTheory CatLib

#check BlockMorita.column_semisimple
#check BlockMorita.column_rank_le
#check BlockMorita.exists_dual_of_column
#check BlockMorita.finite_indecomposable

example {k I : Type} [Field k] [IsAlgClosed k] [CharZero k] [Finite I]
    {R : Type*} [Ring R] {B : BasedRingData I R} {J : Type*} {C : J → Type*}
    [∀ j, Category.{0} (C j)] [∀ j, MultifusionCategory k (C j)]
    (Q : ∀ j, Categorification B k (C j)) (hc : ∀ j, IsIndecomposableMultitensorCategory (C j)) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  BlockMorita.finite_indecomposable Q hc

#print axioms BlockMorita.exists_dual_of_column
#print axioms BlockMorita.finite_indecomposable
