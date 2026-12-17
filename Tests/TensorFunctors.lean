/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:16:41 +08:00
-/
import CatLib.FusionCategory.Finiteness.TensorFunctors

/-! # Tensor functors between arbitrary fixed fusion categories -/

open CategoryTheory CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    {ι : Type*} (T : ι → C ⥤ D)
    [∀ i, (T i).Additive] [∀ i, (T i).Monoidal] [∀ i, (T i).Linear k]

example : ∃ s : Finset ι, ∀ i, ∃ j ∈ s, ∃ e : T i ≅ T j, e.hom.IsMonoidal :=
  finite_tensorFunctors k T

example (h : ∀ i j, (e : T i ≅ T j) → e.hom.IsMonoidal → i = j) : Finite ι :=
  finite_of_pairwise_tensorFunctors k T h

#print axioms CatLib.finite_tensorFunctors_over
#print axioms CatLib.finite_tensorFunctors_of_finite_underlying
#print axioms CatLib.finite_tensorFunctors
#print axioms CatLib.finite_of_pairwise_tensorFunctors
