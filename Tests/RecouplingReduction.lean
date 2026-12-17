/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:42:27 +08:00
-/
import CatLib.FusionCategory.GoodReduction.Dimension

/-! # Good and bad primes for rigid coefficient models -/

open CategoryTheory CatLib CatLib.FusionMultiplicity

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [CharZero k]

example (P : N.RigidForm k) : {p : ℕ | p.Prime ∧ ¬ P.CanSpecialize p}.Finite :=
  P.finite_bad_primes

example (P : N.RigidForm k) {p : ℕ} (h : P.CanSpecialize p) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K p) (D : N.RigidForm K),
      Nonempty (FusionCategory K D.Space) ∧ ∀ {n : ℕ} (e : Fin n ≃ I),
        categoryTable k (P.data.numbering e) = categoryTable K (D.data.numbering e) :=
  h.exists_fiber

example {C : Type*} [Category.{0} C] [FusionCategory ℂ C] (gt : IsGroupTheoreticalFusion ℂ C)
    {p : ℕ} (h : HasRecouplingReduction ℂ C p) (X : C) [Simple X] :
    ∃ n : ℕ, 0 < n ∧ fusionFPDim ℂ X = n ∧ ¬ p ∣ n :=
  gt.goodPrime_simple_dimension h X

#print axioms finiteType_specialization
#print axioms Rules.Recoupling.map
#print axioms Rules.RigidForm.exists_finiteType_model
#print axioms Rules.RigidForm.fusion
#print axioms Rules.RigidForm.CanSpecialize.exists_fiber
#print axioms finite_bad_recoupling_primes
#print axioms Rules.RigidForm.pairing_norm
#print axioms RecouplingPresentation.squaredNorm
#print axioms HasRecouplingReduction.not_dvd_squaredNorm
#print axioms AreCategoricallyMoritaEquivalent.integral
#print axioms IsGroupTheoreticalFusion.integral
#print axioms squaredNorm_eq_fpDim_sq
#print axioms HasRecouplingReduction.not_dvd_simple_square
#print axioms IsGroupTheoreticalFusion.goodPrime_simple_dimension
