/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:08:38 +08:00
-/
import CatLib.RepresentationTheory.Projective.CyclicExpansion
import CatLib.NumberTheory.CyclicExpansion.Recovery

/-! # Constant traces and the maximal lattice rank -/

open CatLib CyclicExpansion BandedFamily Filter Module Topology
open scoped LaurentPolynomial

private theorem two_expansion : IsCyclicExpansion (fun _ _ => 2) 2 := by
  refine ⟨0, Fin.elim0, fun α => α.elim0, 0, 0, fun p _ _ =>
    ⟨0, fun n => by simp, fun a _ => ?_⟩⟩
  rw [show (2 : ℤ[T;T⁻¹]) = 1+1 from one_add_one_eq_two.symm, map_add, map_one]
  norm_num [cyclicTerm]

private theorem two_nonunit : ¬ IsUnit (2 : ℤ[T;T⁻¹]) := by
  intro h
  have hu := h.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1)
  rw [show (2 : ℤ[T;T⁻¹]) = 1+1 from one_add_one_eq_two.symm, map_add, map_one] at hu
  norm_num [Int.isUnit_iff] at hu

private theorem two_ne : (2 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h
  rw [show (2 : ℤ[T;T⁻¹]) = 1+1 from one_add_one_eq_two.symm, map_add, map_one,map_zero] at he
  norm_num at he

-- Uniqueness and recovery use normalized prime-to-the-order averages.
example (m : ℤ) : Tendsto (average (fun _ _ => 2) m) atTop
    (𝓝 ((2 : ℤ[T;T⁻¹]).coeff m : ℂ)) := tendsto_average two_expansion m

example {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion (fun _ _ => 2) P) : P = 2 :=
  CyclicExpansion.unique h two_expansion

-- The shift k need not be zero for this obstruction.
example (k : ℤ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ (U : Module.End ℂ V) (D : ℝ), 0 < D → (finrank ℂ V : ℝ) ≤ (3/2) * D →
        IsScaledTrace (fun _ _ => 2) k r A U D → ¬IsOfFinOrder U := by
  filter_upwards [eventually_infinite_of_dimension two_expansion two_ne
    two_nonunit (B := 3/2) (by norm_num) k] with r hr
  intro A ha U D
  exact hr A ha U D

-- A three-component fibre on a square lattice.
example : (1 : BandedFamily (Fin 2) (Fin 3)).HasRankDensity 3 := by
  simpa using (hasRankDensity_one (ι := Fin 2) (κ := Fin 3))

example (Q : BandedFamily (Fin 2) (Fin 3)) : ¬ Q.HasRankDensity (7/2) := by
  intro h
  have := h.le_card
  norm_num at this

#print axioms CatLib.finite_order_trace_basis
#print axioms CatLib.CyclicExpansion.tendsto_average
#print axioms CatLib.CyclicExpansion.unique
#print axioms CatLib.CyclicExpansion.exists_eigenMass
#print axioms CatLib.CyclicExpansion.exists_rank_gap
#print axioms CatLib.CyclicExpansion.sum_abs_coeff_add_density_le
#print axioms CatLib.CyclicExpansion.rank_density_of_limit
#print axioms CatLib.BandedFamily.HasRankDensity.eventually_le_finrank_range
#print axioms CatLib.BandedFamily.hasRankDensity_one
#print axioms CatLib.ProjectiveRep.isOfFinOrder_conjugation_iff
#print axioms CatLib.ProjectiveRep.exists_infinite_order_test
#print axioms CatLib.ProjectiveRep.eventually_infinite_image
#print axioms CatLib.ProjectiveRep.eventually_infinite_order_of_banded_word
