/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:38:09 +08:00
-/
module

public import CatLib.Classification.RankFive.DescentMatrix
import Mathlib.Tactic.Ring

/-! # A determinant-one normalization in odd rank

For rank five, the reciprocal square root used to normalize the signed
matrix is already in the field of its entries. Its sign is fixed by taking
the determinant of the new matrix to be one. In particular the product
of the row signs is the sign of the induced permutation.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.DescentMatrix
open Matrix
variable (m : DescentMatrix)
set_option maxHeartbeats 450000

theorem E_ne : (m.E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.pos.ne'

theorem det_sq : m.S.det ^ 2 = (m.E : ℂ) ^ 5 := by
  rw [pow_two, ← Matrix.det_mul, m.square, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin]

theorem det_ne : m.S.det ≠ 0 := by
  intro e
  exact pow_ne_zero 5 m.E_ne (m.det_sq.symm.trans (by rw [e, zero_pow (by decide)]))

def normalization : ℂ := (m.E : ℂ) ^ 2 / m.S.det

private theorem normalization_ne : m.normalization ≠ 0 := div_ne_zero (pow_ne_zero 2 m.E_ne) m.det_ne

private theorem normalization_sq : m.normalization ^ 2 = (m.E : ℂ)⁻¹ := by
  rw [normalization, div_pow, m.det_sq, ← pow_mul, show 2 * 2 = 4 by decide,
    pow_succ (m.E : ℂ) 4, ← one_div (m.E : ℂ)]
  exact (div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 m.E_ne) m.E_ne) m.E_ne).mpr
    (one_mul _).symm

/-- The symmetric orthogonal matrix of determinant one. -/
def T : Matrix (Fin 5) (Fin 5) ℂ := m.normalization • m.S

theorem T_apply (i j : Fin 5) :
    m.T i j = ((m.E : ℂ) ^ 2 / m.S.det) * m.S i j := rfl

theorem T_det : m.T.det = 1 := by
  rw [T, Matrix.det_smul, Fintype.card_fin, pow_succ m.normalization 4, mul_assoc,
    show m.normalization * m.S.det = (m.E : ℂ) ^ 2 from div_mul_cancel₀ _ m.det_ne,
    show 4 = 2 * 2 by decide, pow_mul, m.normalization_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 m.E_ne)]

theorem T_symm (i j : Fin 5) : m.T i j = m.T j i := by
  rw [m.T_apply, m.T_apply, show m.S i j = m.S j i from congrArg (fun A => A j i) m.symm]

theorem T_square : m.T * m.T = 1 := by
  rw [T, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, m.normalization_sq, m.square,
    smul_smul, inv_mul_cancel₀ m.E_ne, one_smul]

theorem T_dot (i j : Fin 5) :
    ∑ k, m.T i k * m.T j k = if i = j then 1 else 0 := by
  rw [← Matrix.one_apply, ← m.T_square, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _ => congrArg _ (m.T_symm j k))

theorem T_ne (i : Fin 5) : m.T i 0 ≠ 0 := mul_ne_zero m.normalization_ne (m.ne i)

theorem T_weight (i : Fin 5) : m.T i 0 ^ 2 = (m.q i : ℂ) := by
  change (m.normalization * m.S i 0) ^ 2 = _
  rw [mul_pow, m.normalization_sq, m.weight, div_eq_mul_inv, mul_comm]

theorem T_ratio (i j : Fin 5) : m.T i j / m.T i 0 = m.S i j / m.S i 0 :=
  mul_div_mul_left _ _ m.normalization_ne

theorem T_integral (i j : Fin 5) : IsIntegral ℤ (m.T i j / m.T i 0) :=
  (m.T_ratio i j).symm ▸ m.integral i j

theorem T_mem (i j : Fin 5) : m.T i j ∈ m.K := by
  have hE : (m.E : ℂ) ∈ m.K := by
    have h := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℂ => A 0 0) m.square
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    rw [← h]
    exact sum_mem (fun k _ => mul_mem (m.mem 0 k) (m.mem k 0))
  let A : Matrix (Fin 5) (Fin 5) m.K := Matrix.of fun a b => ⟨m.S a b, m.mem a b⟩
  have hd : m.S.det ∈ m.K := by
    have e : m.K.val A.det = m.S.det := m.K.val.toRingHom.map_det A
    rw [← e]
    exact A.det.property
  rw [m.T_apply]
  exact mul_mem (div_mem (pow_mem hE _) hd) (m.mem i j)

theorem T_real (i j : Fin 5) : ((m.T i j).re : ℂ) = m.T i j := by
  let A := m.S.map Complex.re
  have e : Complex.ofRealHom.mapMatrix A = m.S := Matrix.ext (fun a b => m.real a b)
  have hd : (A.det : ℂ) = m.S.det :=
    (Complex.ofRealHom.map_det A).trans (congrArg Matrix.det e)
  have t : m.T i j = ((m.E ^ 2 / A.det * (m.S i j).re : ℝ) : ℂ) := by
    rw [m.T_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, hd, m.real]
  rw [t, Complex.ofReal_re]

variable (σ : ℂ ≃ₐ[ℚ] ℂ)

/-- Galois sign of each normalized row. -/
def ε (i : Fin 5) : ℂ := σ (m.T i 0) / m.T (m.π σ i) 0

theorem ε_sq (i : Fin 5) : m.ε σ i ^ 2 = 1 := by
  rw [ε, div_pow, ← map_pow, m.T_weight, m.T_weight, m.qaction,
    div_self (Complex.ofReal_ne_zero.mpr (m.qpos _).ne')]

theorem T_action (i j : Fin 5) : σ (m.T i j) = m.ε σ i * m.T (m.π σ i) j := by
  have h : σ (m.T i j / m.T i 0) = m.T (m.π σ i) j / m.T (m.π σ i) 0 := by
    rw [m.T_ratio, m.T_ratio, m.action]
  rw [map_div₀] at h
  rw [(div_eq_iff ((map_ne_zero σ).mpr (m.T_ne i))).mp h, ε]
  ring

theorem prod_ε : ∏ i, m.ε σ i = (((m.π σ).sign : ℤ) : ℂ) := by
  have h : σ.toRingHom.mapMatrix m.T =
      diagonal (m.ε σ) * m.T.submatrix (m.π σ) id := by
    ext i j
    rw [diagonal_mul]
    exact m.T_action σ i j
  have e := σ.toRingHom.map_det m.T
  rw [h, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, m.T_det,
    map_one, mul_one] at e
  rcases Int.units_eq_one_or (m.π σ).sign with u|u <;> simpa [u, neg_eq_iff_eq_neg] using e.symm

end CatLib.RankFive.DescentMatrix
