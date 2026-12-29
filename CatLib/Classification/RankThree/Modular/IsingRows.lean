/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:44:58 +08:00
-/
module

public import CatLib.Modular.PointedCriterion
public import CatLib.Models.Ising.Symbols
import CatLib.FusionRing.Grading.PrimePower

/-! # Reconstructing the Ising rows

The vacuum row `(1,1,d)`, with `d²=2`, determines S and all fusion
multiplicities in a rank-three modular datum. Orthogonality alone allows
a second candidate, but that candidate has a normalized entry `1/3`
and is therefore excluded by the integral row ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Just the vacuum row, in the order unit, fermion, spin. -/
structure IsingVacuumRow (D : ModularDatum ℂ I) (e : Fin 3 ≃ I) : Prop where
  unit : e 0 = D.vacuum
  fermion : D.S D.vacuum (e 1) = 1
  spin : D.S D.vacuum (e 2) ^ 2 = 2

namespace IsingVacuumRow
variable {D : ModularDatum ℂ I} {e : Fin 3 ≃ I} (h : D.IsingVacuumRow e)
local notation "o" => e 0
local notation "a" => e 1
local notation "x" => e 2
local notation "d" => D.S D.vacuum x

include h

theorem spin_dual : D.based.dual x = x := by
  obtain ⟨i,hi⟩ := e.surjective (D.based.dual x)
  have hd := D.dim_dual x
  rw [← hi] at hd
  fin_cases i
  · change D.S D.vacuum o = d at hd
    rw [h.unit, D.dim_vacuum] at hd
    have hs := h.spin
    rw [← hd] at hs
    norm_num at hs
  · change D.S D.vacuum a = d at hd
    have hs := h.spin
    rw [← hd, h.fermion] at hs
    norm_num at hs
  · exact hi.symm

theorem fermion_dual : D.based.dual a = a := by
  obtain ⟨i,hi⟩ := e.surjective (D.based.dual a)
  fin_cases i
  · have hu : D.based.dual o = o := by
      apply D.based.basis.injective
      rw [← D.based.anti_basis, h.unit, D.vacuum_basis, map_one]
      rfl
    exact False.elim ((by decide : (0 : Fin 3) ≠ 1) (e.injective (D.based.dual.injective
      (hu.trans hi))))
  · exact hi.symm
  · exact False.elim ((by decide : (2 : Fin 3) ≠ 1) (e.injective (D.based.dual.injective
      (h.spin_dual.trans hi))))

theorem globalDimension : (∑ i, D.S D.vacuum i ^ 2) = 4 := by
  rw [← Equiv.sum_comp e, Fin.sum_univ_three, h.unit, D.dim_vacuum, h.fermion, h.spin]
  norm_num

private theorem off :
    1 + D.S a a + d * D.S a x = 0 := by
  have ort := D.row_orthogonality D.vacuum a
  have ne : D.vacuum ≠ a := by rw [← h.unit]; exact e.injective.ne (by decide)
  rw [h.fermion_dual, ite_eq_right ne, ← Equiv.sum_comp e, Fin.sum_univ_three, h.unit,
    D.dim_vacuum, D.symmetric.apply D.vacuum a, h.fermion] at ort
  linear_combination ort

theorem mixed : D.S a x = -d := by
  have norm := D.row_orthogonality a a
  rw [h.fermion_dual, ite_eq_left rfl, h.globalDimension,
    ← Equiv.sum_comp e, Fin.sum_univ_three, h.unit, D.symmetric.apply D.vacuum a,
    h.fermion] at norm
  have factor : (D.S a x + d) * (3 * D.S a x - d) = 0 := by
    linear_combination norm - (D.S a a - 1 - d * D.S a x) * h.off -
      (D.S a x ^ 2 + 1) * h.spin
  rcases mul_eq_zero.mp factor with h₁ | h₂
  · exact eq_neg_of_add_eq_zero_left h₁
  · have rat : D.S a x / d = ((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) := by
      push_cast
      field_simp [D.dim_ne_zero]
      linear_combination h₂
    have int := D.normalizedEntry_isIntegral a x
    rw [rat] at int
    exact False.elim ((by decide : ¬ 3 ∣ (1 : ℕ))
      (dvd_of_integral_natCast_div (by decide) int))

theorem fermion_self : D.S a a = 1 := by
  have z := h.off
  rw [h.mixed] at z
  linear_combination z + h.spin

theorem spin_self : D.S x x = 0 := by
  have ort := D.row_orthogonality D.vacuum x
  have ne : D.vacuum ≠ x := by rw [← h.unit]; exact e.injective.ne (by decide)
  rw [h.spin_dual, ite_eq_right ne, ← Equiv.sum_comp e, Fin.sum_univ_three, h.unit,
    D.dim_vacuum, D.symmetric.apply D.vacuum x, h.fermion, D.symmetric.apply a x, h.mixed] at ort
  apply mul_left_cancel₀ (D.dim_ne_zero x)
  linear_combination ort

/-- All nine entries, including the sign of the spin dimension. -/
theorem matrix (i j : Fin 3) : D.S (e i) (e j) =
    !![1, 1, d; 1, 1, -d; d, -d, 0] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [h.fermion_self, h.mixed, h.spin_self, h.unit, h.fermion, D.dim_vacuum,
      D.symmetric.apply a x, D.symmetric.apply D.vacuum x, D.symmetric.apply D.vacuum a]

theorem fermion_row (i : Fin 3) :
    D.columnCharacter (e i) (D.based.basis a) = ![1,1,-1] i := by
  rw [columnCharacter_basis, ← h.unit, h.matrix, h.matrix]
  fin_cases i <;> simp [D.dim_ne_zero]

theorem spin_row (i : Fin 3) :
    D.columnCharacter (e i) (D.based.basis x) = ![d,-d,0] i := by
  rw [columnCharacter_basis, ← h.unit, h.matrix, h.matrix]
  fin_cases i <;> simp [h.unit]

theorem fermion_squared : D.based.basis a * D.based.basis a = 1 := by
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  change D.columnCharacter (e i) (D.based.basis a * D.based.basis a) = D.columnCharacter (e i) 1
  rw [map_mul, h.fermion_row, map_one]
  fin_cases i <;> simp

theorem fermion_spin : D.based.basis a * D.based.basis x = D.based.basis x := by
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  change D.columnCharacter (e i) (D.based.basis a * D.based.basis x) = D.columnCharacter (e i) (D.based.basis x)
  rw [map_mul, h.fermion_row, h.spin_row]
  fin_cases i <;> simp

theorem spin_squared : D.based.basis x * D.based.basis x = 1 + D.based.basis a := by
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  change D.columnCharacter (e i) (D.based.basis x * D.based.basis x) = D.columnCharacter (e i) (1 + D.based.basis a)
  rw [map_mul, h.spin_row, map_add, map_one, h.fermion_row]
  fin_cases i <;> simp [← pow_two, h.spin] <;> norm_num

/-- The integral row products agree with the Ising multiplication table. -/
theorem coeff (i j l : Fin 3) :
    D.based.coeff (e i) (e j) (e l) = if Ising.fusion i j l then 1 else 0 := by
  have h₁ : D.based.basis.repr 1 = Finsupp.single o 1 := by
    rw [h.unit, ← D.vacuum_basis, Module.Basis.repr_self]
  have h₀ : D.based.basis o = 1 := by rw [h.unit, D.vacuum_basis]
  have h₂ := (mul_comm _ _).trans h.fermion_spin
  fin_cases i <;> fin_cases j <;>
    simp [PositiveBasis.coeff, h₀, h.fermion_squared, h.fermion_spin, h₂, h.spin_squared,
      h₁, Finsupp.single_apply, Ising.fusion] <;> fin_cases l <;> decide

/-- Balancing forces the fermion twist even before categorification. -/
theorem fermion_twist : (↑(D.T a)⁻¹ : ℂ) = -1 := by
  have b := D.balancing x x
  rw [h.spin_self, mul_zero, ← Equiv.sum_comp e, Fin.sum_univ_three,
    h.coeff, h.coeff, h.coeff, h.unit, D.T_vacuum, D.dim_vacuum, h.fermion] at b
  norm_num [Ising.fusion] at b
  rw [Units.val_inv_eq_inv_val]
  linear_combination -b

end IsingVacuumRow
end CatLib.ModularDatum
