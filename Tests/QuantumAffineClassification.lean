/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:53:51 +08:00
-/
import CatLib.HopfAlgebra.Quantum.Affine.Classification

open CatLib.QuantumGroup CatLib.QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] (C : CartanDatum I) (h : C.IsFiniteType)
  (q : ℂˣ) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include h hq in
example (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]
    [IsSimpleModule (QuantumAffine C q) V] (hv : IsTypeOne C q V) :
    ∃! P : I → Polynomial ℂ, (∀ i, (P i).Monic ∧ (P i).coeff 0 ≠ 0) ∧
      HasDrinfeldTuple C q V fun i => Polynomial.C ((P i).coeff 0)⁻¹ * P i :=
  (simple_typeOne_classification C h q hq).1 V hv

include h hq in
example (P : I → Polynomial ℂ) (hp : ∀ i, (P i).Monic ∧ (P i).coeff 0 ≠ 0) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module (QuantumAffine C q) V)
      (_ : IsScalarTower ℂ (QuantumAffine C q) V),
      FiniteDimensional ℂ V ∧ IsSimpleModule (QuantumAffine C q) V ∧ IsTypeOne C q V ∧
        HasDrinfeldTuple C q V fun i => Polynomial.C ((P i).coeff 0)⁻¹ * P i :=
  (simple_typeOne_classification C h q hq).2.2 P hp
