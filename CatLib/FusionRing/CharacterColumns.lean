/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:44:08 +08:00
-/
module

public import CatLib.FusionRing.CharacterOrthogonality
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Normalized character tables and formal codegrees

For a complete square family of distinct characters, duality and character
orthogonality give both column orthogonality and the reciprocal sum rule.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open Matrix
open scoped Classical ComplexConjugate
variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A]

/-- The regular character matrix, normalized by the square roots of its
formal codegrees, is unitary. -/
theorem normalizedCharacterMatrix_unitary (B : BasedRingData I A) (χ : I → A →+* ℂ)
    (distinct : Function.Injective χ) (dual : ∀ a i,χ a (B.basis (B.dual i))=star (χ a (B.basis i)))
    (e : I) (one : B.basis e=1) :
    let w := fun a => (Real.sqrt (∑ i, ‖χ a (B.basis i)‖^2))⁻¹
    let U := Matrix.of (fun i j => (w i:ℂ)*χ i (B.basis j))
    Uᴴ * U = 1 := by
  let n (a : I) := ∑ i,‖χ a (B.basis i)‖^2
  have pos (a) : 0<n a := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨e,Finset.mem_univ _,by simp [one]⟩
  let w (a) := (Real.sqrt (n a))⁻¹
  intro w' U
  apply mul_eq_one_comm.mp
  ext a b
  have product : (U*Uᴴ) a b=((w a*w b:ℝ):ℂ)*∑ i,χ a (B.basis i)*star (χ b (B.basis i)) := by
    rw [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,Matrix.of_apply,Matrix.conjTranspose_apply,star_mul,Complex.ofReal_mul,
      Complex.star_def,Complex.conj_ofReal]
    ring
  rw [product]
  by_cases eq : a=b
  · subst b
    have s : (∑ i,χ a (B.basis i)*star (χ a (B.basis i)))=(n a:ℂ) := by
      simp only [n,Complex.ofReal_sum,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,Complex.star_def]
      exact Finset.sum_congr rfl fun i _ => mul_comm ..
    rw [s,Matrix.one_apply_eq]
    exact_mod_cast (show w a*w a*n a=1 by
      unfold w
      rw [←mul_inv,←pow_two,Real.sq_sqrt (pos a).le,inv_mul_cancel₀ (pos a).ne'])
  · have z := B.character_orthogonality (χ a) (χ b) (distinct.ne eq)
    simp_rw [dual] at z
    rw [z,mul_zero,Matrix.one_apply_ne eq]

/-- Column orthogonality in the basis of simple classes, with reciprocal
formal codegrees as weights. A full family of distinct characters and a
unit basis vector suffice. -/
theorem character_column_orthogonality (B : BasedRingData I A) (χ : I → A →+* ℂ)
    (distinct : Function.Injective χ) (dual : ∀ a i,χ a (B.basis (B.dual i)) = star (χ a (B.basis i)))
    (e : I) (one : B.basis e = 1) (j k : I) :
    ∑ a, (star (χ a (B.basis j)) * χ a (B.basis k)) / (∑ i, ‖χ a (B.basis i)‖^2 : ℝ) =
      if j = k then 1 else 0 := by
  let f (a : I) := ∑ i, ‖χ a (B.basis i)‖^2
  let w := fun a => (Real.sqrt (f a))⁻¹
  let U := Matrix.of (fun a i => (w a : ℂ) * χ a (B.basis i))
  have table : Uᴴ * U = 1 := B.normalizedCharacterMatrix_unitary χ distinct dual e one
  have eq := congrArg (fun M : Matrix I I ℂ => M j k) table
  rw [Matrix.mul_apply,Matrix.one_apply] at eq
  refine _root_.Eq.trans (Finset.sum_congr rfl fun a _ => ?_) eq
  change _ / (f a : ℂ) = star ((w a : ℂ) * χ a (B.basis j)) * ((w a : ℂ) * χ a (B.basis k))
  have ww : (w a : ℂ) * (w a : ℂ) = (f a : ℂ)⁻¹ := by
    exact_mod_cast (show w a * w a = (f a)⁻¹ by
      rw [show w a = _ from rfl,←mul_inv,←sq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)])
  have real : star (w a : ℂ) = (w a : ℂ) := Complex.conj_ofReal _
  rw [star_mul,real]
  rw [div_eq_mul_inv,←ww]
  ring

/-- The reciprocal formal codegrees sum to one. -/
theorem sum_inv_character_norm_sq (B : BasedRingData I A) (χ : I → A →+* ℂ)
    (distinct : Function.Injective χ) (dual : ∀ a i,χ a (B.basis (B.dual i)) = star (χ a (B.basis i)))
    (e : I) (one : B.basis e = 1) :
    ∑ a, (∑ i, ‖χ a (B.basis i)‖^2)⁻¹ = 1 := by
  have col := B.character_column_orthogonality χ distinct dual e one e e
  simp only [one,map_one,star_one,one_mul,one_div,ite_true] at col
  exact_mod_cast col

/-- Recover the coefficient of any distinguished basis element using the full
character table. At the unit this is the sum of the character values divided
by their formal codegrees. -/
theorem basisCoeff_eq_character_sum (B : BasedRingData I A) (χ : I → A →+* ℂ)
    (distinct : Function.Injective χ) (dual : ∀ a i, χ a (B.basis (B.dual i)) = star (χ a (B.basis i)))
    (e : I) (one : B.basis e = 1) (i : I) (x : A) :
    (B.basis.repr x i : ℂ) =
      ∑ a, star (χ a (B.basis i)) * χ a x / (∑ k, ‖χ a (B.basis k)‖^2 : ℝ) := by
  let f (a : I) : ℂ := (∑ k, ‖χ a (B.basis k)‖^2 : ℝ)
  let L := (Int.castRingHom ℂ).toIntLinearMap.comp (B.basis.coord i)
  let M : A →ₗ[ℤ] ℂ := ∑ a, (star (χ a (B.basis i)) / f a) • (χ a).toIntLinearMap
  have eq : L = M := by
    apply B.basis.ext
    intro j
    change ((B.basis.repr (B.basis j) i : ℤ) : ℂ) = _
    rw [Module.Basis.repr_self]
    simp only [Finsupp.single_apply]
    have h := B.character_column_orthogonality χ distinct dual e one i j
    simpa [M, LinearMap.sum_apply, f, div_mul_eq_mul_div, eq_comm] using h.symm
  have h := DFunLike.congr_fun eq x
  simpa [L,M,LinearMap.sum_apply,f,div_mul_eq_mul_div] using h

end CatLib.BasedRingData
