/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:59:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusTensor
public import CatLib.HopfAlgebra.Representation.TensorRestriction

/-! # Irreducibility of Frobenius tensor products

The first factor only needs to be irreducible on the small quantum group.
The second is pulled back from the enveloping algebra of the quotient
primitives. No period condition on the first factor is needed in this order.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Hopf
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
local notation "Fr" => frobeniusProjection D odd hl hp

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Specialized D →ₐ[k] Module.End k V}
    {σ : UniversalEnvelopingAlgebra k (quotientLie D) →ₐ[k] Module.End k W}

/-- Every simple representation of the enveloping algebra remains simple
after Frobenius pullback, in arbitrary dimension. -/
theorem frobeniusPullback_irreducible (hσ : IsIrreducibleRep σ) :
    IsIrreducibleRep (σ.comp (Fr).toAlgHom) :=
  hσ.comp_surjective (frobeniusProjection_surjective D odd hl hp)

variable [IsAlgClosed k] [FiniteDimensional k V] [FiniteDimensional k W]

/-- Simplicity of the Steinberg tensor product from simplicity on the small
quantum group and simplicity of the classical factor. -/
theorem frobeniusTensor_irreducible (hρ : IsIrreducibleRep (ρ.comp (small D).val))
    (hσ : IsIrreducibleRep σ) :
    IsIrreducibleRep (tensorRep ρ (σ.comp (Fr).toAlgHom)) := by
  refine isIrreducibleRep_tensorRep_of_restrict (small_hopf D) hρ
    (frobeniusPullback_irreducible D odd hl hp hσ) ?_
  intro x hx
  change σ (Fr x) = _
  rw [frobeniusProjection_small D odd hl hp hx, σ.commutes]

/-- For a reduced first factor the tensor product in the other order is
also simple, via the Frobenius flip. -/
theorem frobeniusTensor_irreducible_swap (hρ : IsIrreducibleRep (ρ.comp (small D).val))
    (hσ : IsIrreducibleRep σ) (hperiod : ∀ i, ρ (specialize D (torus D i)) ^ l = 1) :
    IsIrreducibleRep (tensorRep (σ.comp (Fr).toAlgHom) ρ) :=
  (frobeniusTensor_irreducible D odd hl hp hρ hσ).of_equiv (TensorProduct.comm k V W)
    (frobeniusTensor_flip D odd hl hp ρ σ hperiod)

end CatLib.QuantumGroup.Lusztig
