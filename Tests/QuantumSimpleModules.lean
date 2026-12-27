/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:29:14 +08:00
-/
import CatLib.HopfAlgebra.Quantum.HighestWeight.SignTwist
import Mathlib.Analysis.Complex.Polynomial.Basic

open CatLib.QuantumGroup Hopf
open scoped TensorProduct

variable {I V : Type*} [Fintype I] (D : Datum ℂ I) (hD : D.IsFiniteType)
  (hq : ¬ IsOfFinOrder D.q)
  [AddCommGroup V] [Module ℂ V] [Module (U D) V] [IsScalarTower ℂ (U D) V]
  [FiniteDimensional ℂ V] [IsSimpleModule (U D) V]

include hD hq

example (x : I → ℤ) (hx : 0 ≤ x) :
    IsSimpleModule (U D) (highestSimple D x) ∧ FiniteDimensional ℂ (highestSimple D x) :=
  ⟨highestSimple_simple hD hq x, highestSimple_finite hD hq hx⟩

example (hV : D.IsTypeOneModule V) :
    ∃! x : I → ℤ, 0 ≤ x ∧ Nonempty (V ≃ₗ[U D] highestSimple D x) :=
  existsUnique_highestSimple V hD hq hV

example :
    ∃ (x : I → ℤ) (σ : U D →ₐ[ℂ] Module.End ℂ ℂ), 0 ≤ x ∧
      ∃ f : V ≃ₗ[ℂ] highestSimple D x ⊗[ℂ] ℂ,
        IsRepHom (Algebra.lsmul ℂ ℂ V)
          (tensorRep (Algebra.lsmul ℂ ℂ (highestSimple D x)) σ) f.toLinearMap :=
  exists_equiv_tensor_oneDim V hD hq
