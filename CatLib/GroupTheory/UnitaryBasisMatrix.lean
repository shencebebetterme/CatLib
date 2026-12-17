/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:22:44 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryBasis
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Gram matrices over finite fields -/

public section
namespace CatLib.Unitary

open Matrix

/-- Every invertible Hermitian matrix over the quadratic extension of a finite
field is the Gram matrix of a basis for the standard form. -/
theorem exists_gram {F : Type*} [Field F] [Finite F] [StarRing F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ}
    (hq : 2 ≤ Q) (card : Nat.card F = Q ^ 2) (star_pow : ∀ x : F, star x = x ^ Q)
    (B : Matrix ι ι F) (herm : Bᴴ = B) (unit : IsUnit B) :
    ∃ P : Matrix ι ι F, IsUnit P ∧ Pᴴ * P = B := by
  let form (x y : ι → F) := star x ⬝ᵥ B *ᵥ y
  have add (x y z) : form x (y + z) = form x y + form x z := by
    simp only [form, mulVec_add, dotProduct_add]
  have smul (x y) (a : F) : form x (a • y) = a * form x y := by
    simp only [form, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have sym (x y) : form y x = star (form x y) :=
    (Matrix.IsHermitian.star_dotProduct_mulVec_comm (A := B) herm x y).symm
  have nd (x : ι → F) (zero : ∀ y, form x y = 0) : x = 0 := by
    have h := nondegenerate_of_det_ne_zero ((isUnit_iff_isUnit_det B).mp unit).ne_zero
    funext i
    exact star_eq_zero.mp (congrFun (h.eq_zero_of_ortho (v := star x) zero) i)
  obtain ⟨b, ortho⟩ := exists_orthonormal_basis hq card star_pow form add smul sym nd
    (Module.finrank_fintype_fun_eq_card F)
  let e := Fintype.equivFin ι
  let U : Matrix ι ι F := Matrix.of fun i j => b (e j) i
  let P := Uᴴ * B
  have pu : P * U = 1 := by
    unfold P
    rw [Matrix.mul_assoc]
    ext i j
    rw [Matrix.one_apply]
    have h := ortho (e i) (e j)
    simp only [e.injective.eq_iff] at h
    exact h
  have up : U * P = 1 := mul_eq_one_comm.mp pu
  refine ⟨P, ⟨⟨P, U, pu, up⟩, rfl⟩, ?_⟩
  have adj : Pᴴ = B * U := by
    unfold P
    rw [conjTranspose_mul, herm, conjTranspose_conjTranspose]
  rw [adj, Matrix.mul_assoc, up, Matrix.mul_one]

end CatLib.Unitary
