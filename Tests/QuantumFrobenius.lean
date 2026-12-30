/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:15:30 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.FrobeniusRaw
import CatLib.HopfAlgebra.Quantum.Steinberg

/-! # Quantum Frobenius at odd order -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open scoped TensorProduct Pointwise
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hedge : ∀ i j, i ≠ j → D.mult i j < l)

local notation "Fr" => frobeniusProjection D odd hl hp

example (i : ι) : Fr (dp D .pos i (l+1)) = 0 := by
  rw [frobeniusProjection_dp, ite_eq_right]
  exact fun h => (show ¬ l ∣ 1 from by rw [Nat.dvd_one]; omega)
    ((Nat.dvd_add_right (dvd_refl l)).mp h)

example (s : Half) (i : ι) :
    Fr (dp D s i l) = UniversalEnvelopingAlgebra.ι k (periodRoot D odd hl hp s i) :=
  frobeniusProjection_period D odd hl hp s i

example [DecidableEq ι] :
    Function.Surjective (serreComparison D odd hl hp) :=
  serreComparison_surjective D odd hl hp

include hedge in
example (x : Specialized D) :
    Algebra.TensorProduct.map (AlgHom.id k _) (Fr).toAlgHom (Coalgebra.comul x) = x ⊗ₜ[k] 1 ↔
      x ∈ small D := frobeniusProjection_coinvariant_iff D odd hl hp hedge x

example (x : ι → ℤ) (hx : 0 ≤ x) (h : 0 < l) :
    ∃! p : (ι → ℤ) × (ι → ℤ), (∀ i, 0 ≤ p.1 i ∧ p.1 i < l) ∧
      0 ≤ p.2 ∧ x = p.1 + (l : ℤ) • p.2 := existsUnique_restricted_weight h hx

#print axioms CatLib.QuantumGroup.Lusztig.dp_split
#print axioms CatLib.QuantumGroup.Lusztig.small_hopf
#print axioms CatLib.QuantumGroup.Lusztig.reducedSmall_hopf
#print axioms CatLib.QuantumGroup.Lusztig.small_normal
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusProjection_dp
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusProjection_surjective
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusProjection_eq_zero
#print axioms CatLib.QuantumGroup.Lusztig.reduce_one_eq_zero_iff_left
#print axioms CatLib.QuantumGroup.Lusztig.reduce_one_eq_zero_iff_right
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusProjection_coinvariant_iff
#print axioms CatLib.QuantumGroup.Lusztig.serreComparison_surjective
#print axioms CatLib.QuantumGroup.Lusztig.existsUnique_restricted_weight
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusTensor_flip
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusTensor_boundedHighest
#print axioms CatLib.QuantumGroup.Lusztig.Highest.equiv_of_period
#print axioms CatLib.QuantumGroup.Lusztig.GradedHighest.steinberg
#print axioms CatLib.QuantumGroup.Lusztig.Highest.toGradedHighest_of_integral
#print axioms CatLib.QuantumGroup.Lusztig.Highest.integral_equiv
#print axioms CatLib.QuantumGroup.Lusztig.Highest.exists_grading
#print axioms CatLib.QuantumGroup.Lusztig.Highest.raw_equiv
#print axioms CatLib.QuantumGroup.Lusztig.GradedHighest.lower_one_zero
#print axioms CatLib.QuantumGroup.Lusztig.GradedHighest.factors_through_frobenius
#print axioms CatLib.QuantumGroup.Lusztig.GradedHighest.exists_periodHighest

section
open CategoryTheory Hopf
variable {K I : Type} [Field K] [CharZero K] [Fintype I] {C : Datum K I}
  {n : ℕ} (ho : Odd n) (hn : 1 < n) (pr : ∀ i, IsPrimitiveRoot (C.param i) n)
  (ct : C.toCartanDatum.IsFiniteType) (edge : ∀ i j, i ≠ j → C.mult i j < n)
  {X : WeightModule C} [Simple X] {x : X.obj.V} {b : I → ℕ}

include ho hn pr ct in
example (hx : Highest C X.obj (fun i => (b i : ℤ)) x)
    (nx : x ≠ 0) (ix : X.IntegralWeight (fun i => (b i : ℤ)) x) : GradedHighest b X x :=
  hx.toGradedHighest_of_integral ho hn pr ct nx ix

include ct edge in
example (hx : GradedHighest (n • b) X x) (hi : X.HasIntegralWeights) :
    ∃ (Y : FiniteModuleRep K (UniversalEnvelopingAlgebra K (quotientLie C))) (y : Y.V),
      PeriodHighest C ho hn pr b Y y ∧ y ≠ 0 ∧ IsIrreducibleRep Y.ρ :=
  hx.exists_periodHighest ho hn pr ct hi edge
end
