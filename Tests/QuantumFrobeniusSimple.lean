/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:00:34 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.FrobeniusSimple

/-! # Frobenius tensor products on simple modules -/

open CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig Hopf
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Specialized D →ₐ[k] Module.End k V)
    (σ : UniversalEnvelopingAlgebra k (quotientLie D) →ₐ[k] Module.End k W)

example (hσ : IsIrreducibleRep σ) :
    IsIrreducibleRep (σ.comp (frobeniusProjection D odd hl hp).toAlgHom) :=
  frobeniusPullback_irreducible D odd hl hp hσ

variable [IsAlgClosed k] [FiniteDimensional k V] [FiniteDimensional k W]

example (hρ : IsIrreducibleRep (ρ.comp (small D).val)) (hσ : IsIrreducibleRep σ) :
    IsIrreducibleRep (tensorRep ρ (σ.comp (frobeniusProjection D odd hl hp).toAlgHom)) :=
  frobeniusTensor_irreducible D odd hl hp hρ hσ

example (hρ : IsIrreducibleRep (ρ.comp (small D).val)) (hσ : IsIrreducibleRep σ)
    (hperiod : ∀ i, ρ (specialize D (torus D i)) ^ l = 1) :
    IsIrreducibleRep (tensorRep (σ.comp (frobeniusProjection D odd hl hp).toAlgHom) ρ) :=
  frobeniusTensor_irreducible_swap D odd hl hp hρ hσ hperiod

#print axioms Hopf.tensorRep_range_eq_of_restrict
#print axioms Hopf.isIrreducibleRep_tensorRep_of_restrict
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusProjection_small
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusPullback_irreducible
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusTensor_irreducible
#print axioms CatLib.QuantumGroup.Lusztig.frobeniusTensor_irreducible_swap
