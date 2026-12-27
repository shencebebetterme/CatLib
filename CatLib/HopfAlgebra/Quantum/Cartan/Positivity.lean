/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.FiniteType
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

@[expose] public section
namespace CatLib

/-!
# Finite-type Cartan data have finite Cartan matrices
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

open Matrix

variable (C) in
/-- The square length of an element of the root lattice is the value of the quadratic form of
the symmetrised Cartan matrix. -/
theorem rootNorm_eq_dotProduct (β : I → ℤ) :
    C.rootNorm β = β ⬝ᵥ (Matrix.of C.pairing) *ᵥ β := by
  simp only [rootNorm, form, toWeight_apply, dotProduct, mulVec, of_apply, pairing,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The integral quadratic form and positive definiteness express the same condition. -/
theorem isFiniteType_iff_posDef :
    C.IsFiniteType ↔ (Matrix.of C.pairing).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      simpa [Matrix.conjTranspose_apply, pairing] using C.symm j i
    · simpa [rootNorm_eq_dotProduct] using h x hx
  · intro h x hx
    simpa [rootNorm_eq_dotProduct] using h.2 hx

theorem IsFiniteType.det_pairing_ne_zero (hC : C.IsFiniteType) [DecidableEq I] :
    (Matrix.of C.pairing).det ≠ 0 :=
  (isFiniteType_iff_posDef.mp hC).det_pos.ne'

/-- Forget the chosen symmetrizer to obtain Mathlib's predicate. -/
theorem IsFiniteType.isFiniteCartan (hC : C.IsFiniteType) [DecidableEq I] :
    C.A.IsFiniteCartan := by
  refine ⟨C.diag, C.offDiag_nonpos, ?_, fun i => (C.d i : ℤ), ?_, ?_⟩
  · intro i j
    have hi : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.pos i).ne'
    have hj : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.pos j).ne'
    rw [← mul_eq_zero_iff_left hi, C.symm, mul_eq_zero_iff_left hj]
  · intro i
    change (0 : ℤ) < (C.d i : ℤ)
    exact_mod_cast C.pos i
  · have e : diagonal (fun i => (C.d i : ℤ)) * C.A = Matrix.of C.pairing := by
      ext i j
      rw [diagonal_mul, of_apply, pairing]
    rw [e]
    exact isFiniteType_iff_posDef.mp hC

end CartanDatum

end QuantumGroup
