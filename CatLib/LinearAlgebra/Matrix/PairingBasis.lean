/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:39:18 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralForm.RationalDiagonal
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Choosing bases for nondegenerate symmetric pairings -/

@[expose] public section
namespace CatLib
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type*} [Field k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]

/-- A nondegenerate diagonal form becomes the identity by rescaling
the individual basis vectors. -/
theorem diagonal_pairing_basis (d : ι → k) (h : IsUnit (diagonal d)) :
    ∃ A : (Matrix ι ι k)ˣ, (∃ a : ι → k, A.val = diagonal a) ∧
      A.val * (diagonal d * A.valᵀ) = 1 := by
  have ne : ∀ i, d i ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_diagonal] at h
    exact fun i hi => h (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (d i)⁻¹ (show 0 < 2 by decide)
  have unit : IsUnit (diagonal a) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ e => ?_
    exact inv_ne_zero (ne i) ((ha i).symm.trans (by rw [e]; simp))
  refine ⟨unit.unit,⟨a,rfl⟩,?_⟩
  change diagonal a * (diagonal d * (diagonal a)ᵀ) = _
  rw [diagonal_transpose,diagonal_mul_diagonal,diagonal_mul_diagonal]
  have eq : (fun i => a i * (d i * a i)) = fun _ => (1 : k) := by
    funext i
    rw [mul_left_comm,← pow_two,ha,mul_inv_cancel₀ (ne i)]
  rw [eq,diagonal_one]

/-- Every nondegenerate symmetric form has Gram matrix one in some basis
over an algebraically closed field of characteristic different from two. -/
theorem symmetric_pairing_basis (h₂ : (2 : k) ≠ 0) {W : Matrix ι ι k}
    (u : IsUnit W) (sym : Wᵀ = W) :
    ∃ A : (Matrix ι ι k)ˣ, A.val * (W * A.valᵀ) = 1 := by
  obtain ⟨P,d,np,eq⟩ := IntegralForm.exists_congr_diagonal h₂ (M := W) sym
  have p : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr np)
  have pt := (Matrix.isUnit_transpose P).mpr p
  have du : IsUnit (diagonal d) := eq ▸ ((pt.mul u).mul p)
  obtain ⟨B,_,t⟩ := diagonal_pairing_basis d du
  refine ⟨B * pt.unit,?_⟩
  change B.val * Pᵀ * (W * (B.val * Pᵀ)ᵀ) = _
  rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc Pᵀ,← mul_assoc (Pᵀ * W),eq,t]

end CatLib
