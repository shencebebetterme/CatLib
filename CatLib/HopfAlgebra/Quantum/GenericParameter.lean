/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Presentation
public import Mathlib.GroupTheory.OrderOfElement

/-! # Quantum group parameters of infinite order -/

@[expose] public section
namespace CatLib

variable {K : Type*} [Field K]

/-- `qᵢ - qᵢ⁻¹` is nonzero when `q` is not a root of unity. -/
theorem sub_inv_pow_ne_zero {q : Kˣ} (hq : ¬ IsOfFinOrder q) {e : ℕ} (he : 0 < e) :
    (q : K) ^ e - ((q : K) ^ e)⁻¹ ≠ 0 := by
  intro h
  have h2 : q ^ (e + e) = q ^ 0 := by
    rw [pow_zero, pow_add]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
    nth_rw 2 [sub_eq_zero.mp h]
    exact mul_inv_cancel₀ (pow_ne_zero _ q.ne_zero)
  have := injective_pow_iff_not_isOfFinOrder.mpr hq h2
  omega

/-- A parameter that is not a root of unity differs from its inverse. -/
theorem sub_inv_ne_zero_of_not_isOfFinOrder {v : Kˣ} (hv : ¬ IsOfFinOrder v) :
    (v : K) - (v : K)⁻¹ ≠ 0 := by
  simpa using sub_inv_pow_ne_zero hv one_pos

namespace QuantumGroup

/-- A fixed Cartan datum gives a Drinfeld–Jimbo algebra at any parameter
of infinite order, regardless of the type. -/
def Datum.ofInfiniteOrder {I : Type*} (C : CartanDatum I) {q : Kˣ}
    (hq : ¬ IsOfFinOrder q) : Datum K I where
  toCartanDatum := C
  q := q
  admissible i := by
    rw [Units.val_pow_eq_pow_val]
    exact sub_ne_zero.mp (sub_inv_pow_ne_zero hq (C.pos i))

end QuantumGroup
end CatLib
