/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:03:45 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicEleven
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-! # Conjugate matrix of the real eleventh cyclotomic basis

The identity for the trace pairing is the one used in Palcoux,
*Grothendieck rings of complex fusion categories, rank 5*, §14.2
(pp. 28–29).
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicEleven
open Finset
open scoped ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {ζ : ℂ} (h : IsPrimitiveRoot ζ 11)

open Matrix

/-- Rows are indexed by powers one through five of the primitive root. -/
def conjugates (ζ : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => basisValue (ζ ^ (i.val + 1)) j

theorem conjugates_symm (i j : Fin 5) :
    conjugates ζ i j = conjugates ζ j i := by
  simp only [conjugates, Matrix.of_apply, basisValue, ← pow_mul, Nat.mul_comm]

include h

theorem map_basisValue (σ : ℂ ≃ₐ[ℚ] ℂ) (i : Fin 5)
    (he : σ ζ = ζ ^ (i.val + 1)) (j : Fin 5) :
    σ (basisValue ζ j) = conjugates ζ i j := by
  change _ = basisValue (ζ ^ (i.val + 1)) j
  have m : j.val + 1 ≤ 11 := by omega
  rw [basisValue, basisValue, conjugate_power h m, map_add, map_pow, map_pow, he,
    conjugate_power (primitive h i) m]

omit h in
private theorem dot (z : ℂ) (hz : IsPrimitiveRoot z 11) (i j : Fin 5) :
    basisValue z i * basisValue z j =
      (z ^ (i.val + j.val + 2) + conj (z ^ (i.val + j.val + 2))) +
        (z ^ (i.val + 11 - j.val) + conj (z ^ (i.val + 11 - j.val))) := by
  have eq : z ^ (i.val + 11 - j.val) = z ^ (i.val + 1) * conj (z ^ (j.val + 1)) := by
    rw [conjugate_power hz (by omega : j.val + 1 ≤ 11), ← pow_add]
    congr 1
    omega
  have eq' : z ^ (i.val + j.val + 2) = z ^ (i.val + 1) * z ^ (j.val + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [basisValue, basisValue, eq, eq', map_mul, map_mul, starRingEnd_self_apply]
  ring

private theorem power_sum (n : ℕ) (hn : n.Coprime 11) :
    ∑ k : Fin 5, ((ζ ^ (k.val + 1)) ^ n + conj ((ζ ^ (k.val + 1)) ^ n)) = -1 := by
  have swap (k : Fin 5) : (ζ ^ (k.val + 1)) ^ n = (ζ ^ n) ^ (k.val + 1) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [swap]
  exact sum_basisValue (h.pow_of_coprime n hn)

theorem trace_pairing (i j : Fin 5) :
    ∑ k, conjugates ζ k i * conjugates ζ k j = if i = j then 9 else -2 := by
  have d (k : Fin 5) := dot _ (primitive h k) i j
  simp only [conjugates, Matrix.of_apply, d]
  rw [sum_add_distrib, power_sum h _ (by fin_cases i <;> fin_cases j <;> decide)]
  split
  next e =>
    subst j
    rw [show i.val + 11 - i.val = 11 by omega]
    have p (k : Fin 5) := (primitive h k).pow_eq_one
    norm_num [p]
  next e =>
    have h' : (i.val + 11 - j.val).Coprime 11 := by
      fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (e rfl)
    rw [power_sum h _ h']
    norm_num

/-- The square of the determinant of the conjugate matrix. -/
theorem det_square : (conjugates ζ).det ^ 2 = 11 ^ 4 := by
  let u : Fin 5 → ℂ := fun _ => 1
  let v : Fin 5 → ℂ := fun _ => -2 / 11
  have eq : (conjugates ζ)ᵀ * conjugates ζ =
      (11 : ℂ) • ((1 : Matrix (Fin 5) (Fin 5) ℂ) + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, trace_pairing h]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, replicateCol_apply, replicateRow_apply, Fintype.sum_unique, u, v]
    split <;> norm_num
  rw [pow_two]
  calc
    _ = ((conjugates ζ)ᵀ * conjugates ζ).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
    _ = _ := by
      rw [eq, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
      norm_num [dotProduct, u, v]

end CatLib.CyclotomicEleven
