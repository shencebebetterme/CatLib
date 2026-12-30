/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:37:16 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
public import Mathlib.Algebra.Group.Pi.Units

/-! # Trivializing invertible symmetric matrices by congruence

For a diagonal symmetric form the congruence can be chosen diagonal.
This retains simultaneous eigenvectors on multiplicity spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix
open scoped Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {F : Type*} [Field F]

/-- Change of basis scaling the independent axes. -/
def diagonalUnits (x : ι → Fˣ) : (Matrix ι ι F)ˣ where
  val := diagonal fun i => (x i).val
  inv := diagonal fun i => ((x i)⁻¹).val
  val_inv := by simp [diagonal_mul_diagonal]
  inv_val := by simp [diagonal_mul_diagonal]

theorem diagonalUnits_conj (x : ι → Fˣ) {A : Matrix ι ι F} (h : A.IsDiag) :
    (diagonalUnits x).val * A * ((diagonalUnits x)⁻¹).val = A := by
  change diagonal (fun i => (x i).val) * A * diagonal (fun i => ((x i)⁻¹).val) = A
  rw [← h.diagonal_diag,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  dsimp
  rw [_root_.mul_comm (x i).val,_root_.mul_assoc,Units.mul_inv,mul_one]

theorem diagonalUnits_congr (x : ι → Fˣ) (A : Matrix ι ι F) (i j : ι) :
    ((diagonalUnits x).val * A * (diagonalUnits x).valᵀ) i j =
      (x i).val * A i j * (x j).val := by
  change (diagonal (fun i => (x i).val) * A * (diagonal fun i => (x i).val)ᵀ) i j = _
  rw [diagonal_transpose,mul_diagonal,diagonal_mul]

variable [IsAlgClosed F] {P : Matrix ι ι F}

theorem diagonal_congruence (h : IsUnit P) (d : P.IsDiag) :
    ∃ x : ι → Fˣ, (diagonalUnits x).val * P * (diagonalUnits x).valᵀ = 1 := by
  have u : ∀ i, IsUnit (P i i) :=
    Pi.isUnit_iff.mp (isUnit_diagonal.mp (d.diagonal_diag.symm ▸ h : IsUnit (diagonal P.diag)))
  choose v hv using fun i => IsAlgClosed.exists_pow_nat_eq (P i i)⁻¹ (show 0 < 2 by decide)
  have nz (i : ι) : v i ≠ 0 := fun e => inv_ne_zero (u i).ne_zero
    ((hv i).symm.trans (by rw [e,zero_pow (by decide : 2 ≠ 0)]))
  refine ⟨fun i => Units.mk0 (v i) (nz i),?_⟩
  ext i j
  rw [diagonalUnits_congr,Units.val_mk0,Units.val_mk0]
  obtain rfl|ne := eq_or_ne i j
  · rw [_root_.mul_comm (v i),_root_.mul_assoc,← sq,hv,mul_inv_cancel₀ (u i).ne_zero,one_apply_eq]
  rw [d ne,mul_zero,zero_mul,one_apply_ne ne]

private theorem unit_power_root {x : F} (h : x ≠ 0) {n : ℕ} (p : 0 < n) :
    ∃ a : Fˣ, a.val ^ n = x := by
  obtain ⟨a,e⟩ := IsAlgClosed.exists_pow_nat_eq x p
  have v : a ≠ 0 := by
    rintro rfl
    exact h (e.symm.trans (zero_pow p.ne'))
  exact ⟨Units.mk0 a v,e⟩

/-- The two squared weights of reciprocal diagonal scalings can be
chosen independently. Thus two nonzero corner coefficients can be
normalized simultaneously while preserving the off-diagonal pairings. -/
theorem reciprocal_scales {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b : Fˣ, (a.val^2 * b.val^2) * x = 1 ∧ (a.val^2 * (b⁻¹).val^2) * y = 1 := by
  obtain ⟨a,ha⟩ := unit_power_root (inv_ne_zero (mul_ne_zero hx hy)) (by decide : 0 < 4)
  have nz := mul_ne_zero (pow_ne_zero 2 a.ne_zero) hx
  obtain ⟨b,hb⟩ := unit_power_root (inv_ne_zero nz) (by decide : 0 < 2)
  refine ⟨a,b,?_,?_⟩
  · rw [mul_right_comm,hb,mul_inv_cancel₀ nz]
  rw [Units.val_inv_eq_inv_val,inv_pow,hb,inv_inv]
  calc
    _ = a.val^4 * (x * y) := by ring
    _ = 1 := by rw [ha,inv_mul_cancel₀ (mul_ne_zero hx hy)]

variable [Invertible (2 : F)]

omit [IsAlgClosed F] in
private theorem symmetric_form (s : P.IsSymm) :
    P.toBilin'.toQuadraticMap.associated = P.toBilin' :=
  QuadraticMap.associated_left_inverse F (isSymm_toBilin'_iff_isSymm.mpr s).eq

omit [IsAlgClosed F] in
private theorem matrix_of_symmetric_form (s : P.IsSymm) :
    QuadraticForm.toMatrix' P.toBilin'.toQuadraticMap = P := by
  change LinearMap.BilinForm.toMatrix' P.toBilin'.toQuadraticMap.associated = P
  rw [symmetric_form s,LinearMap.BilinForm.toMatrix'_toBilin']

omit [IsAlgClosed F] in
private theorem symmetric_form_separating (s : P.IsSymm) (h : IsUnit P) :
    P.toBilin'.toQuadraticMap.associated.SeparatingLeft := by
  rw [symmetric_form s,separatingLeft_toBilin'_iff,separatingLeft_iff_det_ne_zero]
  exact ((isUnit_iff_isUnit_det P).mp h).ne_zero

/-- A symmetric invertible matrix over an algebraically closed field of
characteristic different from two is congruent to the identity. -/
theorem symmetric_congruence (h : IsUnit P) (s : P.IsSymm) :
    ∃ X : (Matrix ι ι F)ˣ, X.val * P * X.valᵀ = 1 := by
  have o : (1 : Matrix ι ι F).IsSymm := transpose_one
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_isAlgClosed _ _
    (symmetric_form_separating o isUnit_one) (symmetric_form_separating s h)
  let f := e.toLinearEquiv.toLinearMap
  have q : P.toBilin'.toQuadraticMap.comp f = (1 : Matrix ι ι F).toBilin'.toQuadraticMap :=
    QuadraticMap.ext e.map_app'
  have r := congrArg QuadraticForm.toMatrix' q
  rw [QuadraticForm.toMatrix'_comp,matrix_of_symmetric_form s,matrix_of_symmetric_form o] at r
  obtain ⟨X,hX⟩ := IsUnit.of_mul_eq_one (P * f.toMatrix')
    (a := f.toMatrix'ᵀ) (by rw [← Matrix.mul_assoc]; exact r)
  exact ⟨X,by rw [hX,transpose_transpose]; exact r⟩

end CatLib
