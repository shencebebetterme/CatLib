/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.FiniteType
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace CatLib

/-!
# Bonds in a finite-type Cartan datum
-/

namespace QuantumGroup.CartanDatum
variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

theorem rootNorm_smul_single_add (i j k : I) (x y z : ℤ) :
    C.rootNorm (x • Pi.single i 1 + y • Pi.single j 1 + z • Pi.single k 1) =
      2 * C.d i * x ^ 2 + 2 * C.d j * y ^ 2 + 2 * C.d k * z ^ 2
        + 2 * x * y * (C.d i * C.A i j) + 2 * x * z * (C.d i * C.A i k)
        + 2 * y * z * (C.d j * C.A j k) := by
  simp only [rootNorm_add, rootNorm_smul, rootNorm_single, toWeight_smul, form_add_left,
    form_smul_left, form_smul_right, form_single_left, toWeight_single, simpleRoot]
  ring

/-- (B1.1) In finite type two distinct indices are joined by at most a triple bond. -/
theorem IsFiniteType.cartan_mul_cartan_lt_four {C : CartanDatum I} (hC : C.IsFiniteType)
    {i j : I} (hij : i ≠ j) : C.A i j * C.A j i < 4 := by
  classical
  by_contra hcon
  have hcon' : 4 ≤ C.A i j * C.A j i := not_lt.1 hcon
  have hne : ((-C.A i j) • Pi.single i 1 + (2 : ℤ) • Pi.single j 1 +
      (0 : ℤ) • Pi.single j 1 : I → ℤ) ≠ 0 := by
    intro h0
    have h := congrFun h0 j
    simp [hij.symm] at h
  have hpos := hC _ hne
  rw [rootNorm_smul_single_add, C.diag] at hpos
  have hs := C.symm i j
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.pos i
  have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.pos j
  have h1 : C.A i j ^ 2 * C.d i = C.d j * (C.A i j * C.A j i) := by
    linear_combination C.A i j * hs
  nlinarith [mul_nonneg hdj.le (sub_nonneg.2 hcon')]

end QuantumGroup.CartanDatum
