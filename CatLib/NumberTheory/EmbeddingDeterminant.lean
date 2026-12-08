module

public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Comparing discriminants of two tuples in the same number field -/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix IntermediateField
open scoped Matrix

/-- For two tuples in a common number field, the determinants of their
embedding matrices differ by a rational scalar if the denominator matrix
is nonsingular. Express both tuples in the same rational basis. -/
theorem embedding_determinants_ratio {n : ℕ} (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (degree : Module.finrank ℚ K = n)
    (τ : Fin n → (ℂ ≃ₐ[ℚ] ℂ)) (a d : Fin n → ℂ)
    (ha : ∀ i, a i ∈ K) (hd : ∀ i, d i ∈ K)
    (nz : (Matrix.of (fun i j => τ i (d j))).det ≠ 0) :
    ∃ q : ℚ, (Matrix.of (fun i j => τ i (a j))).det /
      (Matrix.of (fun i j => τ i (d j))).det = (q : ℂ) := by
  let b := Module.finBasisOfFinrankEq ℚ K degree
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => τ i (b j : ℂ)
  have factor (x : Fin n → ℂ) (hx : ∀ i, x i ∈ K) :
      ∃ r : ℚ, (Matrix.of (fun i j => τ i (x j))).det = B.det * (r : ℂ) := by
    let U : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun k j => b.repr ⟨x j,hx j⟩ k
    have mat : Matrix.of (fun i j => τ i (x j)) = B * U.map (Rat.castHom ℂ) := by
      ext i j
      have eq := congrArg ((τ i).toAlgHom.comp K.val) (b.sum_repr ⟨x j,hx j⟩)
      simpa [Matrix.mul_apply,B,U,Algebra.smul_def,mul_comm] using eq.symm
    exact ⟨U.det,by rw [mat,Matrix.det_mul]; exact congrArg (B.det * ·) ((Rat.castHom ℂ).map_det U).symm⟩
  obtain ⟨s,hs⟩ := factor a ha
  obtain ⟨r,hr⟩ := factor d hd
  rw [hr] at nz
  exact ⟨s/r,by rw [hs,hr,Rat.cast_div,mul_div_mul_left _ _ (left_ne_zero_of_mul nz)]⟩

/-- A square of a rational number that is an algebraic integer in ℂ
is the square of an ordinary integer. -/
theorem integral_rational_square {z : ℂ} (q : ℚ) (square : z = (q : ℂ)^2)
    (integral : IsIntegral ℤ z) : ∃ m : ℤ, z = (m : ℂ)^2 := by
  have qi : IsIntegral ℤ (q^2) := (isIntegral_algebraMap_iff (B := ℂ)).mp (by
    simpa [square] using integral)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (qi.of_pow (by decide : 0 < 2))
  change (m : ℚ) = q at hm
  exact ⟨m,by simp [square,← hm]⟩

end CatLib
