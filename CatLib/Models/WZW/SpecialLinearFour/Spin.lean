/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:28:37 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Paths
public import CatLib.LinearAlgebra.CliffordMatrices

/-! # Clifford operators for the four channels of V ⊗ ρ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour.Spin
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

def diag (i j : I) := δ * b j / (b j - b i)
def t (i j : I) := diag i j * ((diag i j - δ) / κ)

theorem t_formula {i j : I} (ne : b i ≠ b j) :
    t i j = δ ^ 2 * b i * b j / (κ * (b j - b i)^2) := by
  have := κ_ne
  have := sub_ne_zero.mpr ne.symm
  unfold t diag
  field_simp
  ring

private theorem t_symm (i j : I) : t i j = t j i := by
  by_cases ne : b i = b j
  · simp only [t,diag,ne]
  rw [t_formula ne,t_formula (Ne.symm ne),sub_sq_comm]
  ring

private theorem phase_ne (i j : I) (n : ℕ) (hn : n = 8 ∨ n = 56) :
    b j ≠ q^n * b i := by
  unfold b
  rw [← pow_add,qmod,qmod (n + _)]
  have v : power j % 64 ≠ (n + power i) % 64 := by
    rcases hn with rfl|rfl
    · exact (show ∀ i j, power j % 64 ≠ (8 + power i) % 64 by decide +kernel) i j
    · exact (show ∀ i j, power j % 64 ≠ (56 + power i) % 64 by decide +kernel) i j
  exact fun e => v (q_prim.injOn_pow (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) e)

theorem t_ne {i j : I} (ne : b i ≠ b j) : 1 - t i j ≠ 0 := by
  rw [t_formula ne]
  have k := κ_ne
  have d := sub_ne_zero.mpr ne.symm
  have eq : κ * (b j - b i)^2 - δ ^ 2 * b i * b j =
      κ * (b j - q^8*b i) * (b j - q^56*b i) := by
    have h : q ^ 56 = (q^8)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add]
      exact q_prim.pow_eq_one
    rw [h,κ,δ]
    have := q_ne
    field_simp
    ring
  rw [one_sub_div (mul_ne_zero k (pow_ne_zero _ d)), eq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero k (sub_ne_zero.mpr (phase_ne i j 8 (.inl rfl))))
    (sub_ne_zero.mpr (phase_ne i j 56 (.inr rfl)))) (mul_ne_zero k (pow_ne_zero _ d))

abbrev U := Finset I
abbrev Mat := Matrix U U ℂ

def form : Matrix I I ℂ :=
  Matrix.of fun i j => if i = j then 1 else -(t i j) / (1 - t i j)

theorem realization :
    ∃ s : I → Mat, (∀ i, s i * s i = 1) ∧
      ∀ i j, s i * s j + s j * s i = (2 * form i j) • (1 : Mat) := by
  let := invertibleOfNonzero (by norm_num : (2 : ℂ) ≠ 0)
  apply clifford_matrices form (by simp [form])
  intro i j
  simp only [form,Matrix.of_apply,t_symm i j,eq_comm (a := i)]

def spin : I → Mat := realization.choose

theorem spin_sq (i : I) : spin i * spin i = 1 := realization.choose_spec.1 i

theorem spin_diag (i j : I) (ne : b i ≠ b j) :
    t i j • (spin i * spin i + spin i * spin i) +
      (1 - t i j) • (spin i * spin j + spin j * spin i) = 0 := by
  have a := realization.choose_spec.2 i j
  change spin i * spin j + spin j * spin i = _ at a
  rw [a,spin_sq,form,Matrix.of_apply,ite_eq_right (fun e => ne (congrArg b e)),smul_smul,
    mul_left_comm,mul_div_cancel₀ _ (t_ne ne)]
  module

end CatLib.WZW.SpecialLinearFour.Spin
