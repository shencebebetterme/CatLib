/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:26:44 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Graph
public import CatLib.Modular.WZW.Twist
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The cyclotomic numbers of type C₃ at level four

The twists are powers of a thirty-second root of unity. The dimensions
lie in the real subfield of the sixteenth cyclotomic field. We use the
basis `1, x, y, z` of that subfield, where the last three entries are
twice the cosines of the first three positive multiples of `π/8`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour

def q : ℂ := Complex.exp (Real.pi / 16 * Complex.I)
def ζ : ℂ := Complex.exp (Real.pi / 8 * Complex.I)

theorem q_sq : q ^ 2 = ζ := by
  rw [q, ζ, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem ζ_primitive : IsPrimitiveRoot ζ 16 := by
  unfold ζ
  convert Complex.isPrimitiveRoot_exp 16 (by decide) using 2
  push_cast
  ring

theorem ζ_eight : ζ ^ 8 = -1 := by
  rw [ζ, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  push_cast
  ring_nf

theorem q_sixteen : q ^ 16 = -1 := by
  rw [show 16 = 2 * 8 from rfl, pow_mul, q_sq, ζ_eight]

/-- Twice the Casimir, written in terms of the row lengths. -/
def exponent (i : Label) : ℕ :=
  let a := i.val 0 + i.val 1 + i.val 2
  let b := i.val 1 + i.val 2
  let c := i.val 2
  a * (a + 6) + b * (b + 4) + c * (c + 2)

theorem casimir (i : Label) : i.casimir = (exponent i : ℝ) / 2 := by
  have a := i.vector_system 0
  have b := i.vector_system 1
  have c := i.vector_system 2
  rw [Weight.casimir_eq_sum]
  norm_num [DynkinType.rank, Fin.sum_univ_three, DynkinType.corootScale, DynkinType.d,
    DynkinType.lacing, DynkinType.cartan, CartanMatrix.C, Matrix.of_apply] at a b c ⊢
  have h₀ : i.vector.val 0 = ((i.val 0 : ℝ) + i.val 1 + i.val 2) / 2 := by linarith
  have h₁ : i.vector.val 1 = ((i.val 0 : ℝ) + 2 * i.val 1 + 2 * i.val 2) / 2 := by linarith
  have h₂ : i.vector.val 2 = ((i.val 0 : ℝ) + 2 * i.val 1 + 3 * i.val 2) / 2 := by linarith
  rw [h₀, h₁, h₂]
  unfold exponent
  push_cast
  ring

theorem twist_pow (i : Label) : i.twist = q ^ exponent i := by
  rw [Weight.twist, casimir, DynkinType.dualCoxeter_C, q, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

def x := 2 * Real.cos (Real.pi / 8)
def y := 2 * Real.cos (2 * (Real.pi / 8))
def z := 2 * Real.cos (3 * (Real.pi / 8))

theorem x_pos : 0 < x :=
  mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos]))

theorem y_pos : 0 < y :=
  mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos]))

theorem z_pos : 0 < z :=
  mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos]))

private theorem twice_cos (n : ℕ) (hn : n ≤ 8) :
    (↑(2 * Real.cos (n * (Real.pi / 8))) : ℂ) = ζ ^ n - ζ ^ (8 - n) := by
  have e : Complex.exp ((n : ℂ) * (Real.pi / 8) * Complex.I) = ζ ^ n := by
    rw [ζ, ← Complex.exp_nat_mul, mul_assoc]
  have f : (ζ ^ n)⁻¹ = -ζ ^ (8 - n) := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← pow_add, Nat.add_sub_of_le hn, ζ_eight, neg_neg]
  push_cast
  rw [Complex.cos, e, neg_mul, Complex.exp_neg, e, f]
  ring

theorem x_eq : (x : ℂ) = ζ - ζ ^ 7 := by simpa [x] using twice_cos 1 (by decide)
theorem y_eq : (y : ℂ) = ζ ^ 2 - ζ ^ 6 := by simpa [y] using twice_cos 2 (by decide)
theorem z_eq : (z : ℂ) = ζ ^ 3 - ζ ^ 5 := by simpa [z] using twice_cos 3 (by decide)

theorem x_sq : x ^ 2 = 2 + y := by
  apply Complex.ofReal_injective
  push_cast
  rw [x_eq, y_eq]
  linear_combination (ζ ^ 6 - 2) * ζ_eight

theorem xy : x * y = x + z := by
  apply Complex.ofReal_injective
  push_cast
  rw [x_eq, y_eq, z_eq]
  linear_combination (ζ ^ 5 - ζ) * ζ_eight

theorem xz : x * z = y := by
  apply Complex.ofReal_injective
  push_cast
  rw [x_eq, y_eq, z_eq]
  linear_combination (ζ ^ 4 - ζ ^ 2) * ζ_eight

theorem y_sq : y ^ 2 = 2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [y_eq]
  linear_combination (ζ ^ 4 - 2) * ζ_eight

theorem yz : y * z = x - z := by
  apply Complex.ofReal_injective
  push_cast
  rw [x_eq, y_eq, z_eq]
  linear_combination (ζ ^ 3 - ζ) * ζ_eight

theorem z_sq : z ^ 2 = 2 - y := by
  apply Complex.ofReal_injective
  push_cast
  rw [y_eq, z_eq]
  linear_combination (ζ ^ 2 - 2) * ζ_eight

end CatLib.WZW.SymplecticFour
