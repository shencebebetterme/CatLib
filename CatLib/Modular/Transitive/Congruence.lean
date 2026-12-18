/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:54:25 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection

/-! # The square-zero layer of the principal congruence group -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open CongruenceProjection
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 900000

theorem layer {R : Type*} [CommRing R] (x : R) (hx : x^2 = 0) :
    let t := upper (1:R)
    let a := upper x
    let s := inversion R
    let b := s*a*s⁻¹
    let c := t*b*t⁻¹*b⁻¹
    Commute a b ∧ Commute c a ∧ Commute c b ∧ t*c*t⁻¹*c⁻¹ = a^2 := by
  let c : SL(2,R) := ⟨!![1-x,x;0,1+x],by
    simp [Matrix.det_fin_two_of]; linear_combination -hx⟩
  have bval : inversion R * upper x * (inversion R)⁻¹ = lower (-x) := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change !![0,-1;1,0]*!![1,x;0,1] = !![1,0;-x,1]*!![0,-1;1,0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  have cval : upper 1 * lower (-x) * (upper 1)⁻¹ * (lower (-x))⁻¹ = c := by
    rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change !![1,1;0,1]*!![1,0;-x,1] = !![1-x,x;0,1+x]*!![1,0;-x,1]*!![1,1;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> simp [hx]
  dsimp only
  rw [bval,cval]
  refine ⟨?_,?_,?_,?_⟩
  · apply Subtype.ext
    change !![1,x;0,1]*!![1,0;-x,1] = !![1,0;-x,1]*!![1,x;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,← sq,hx]
  · apply Subtype.ext
    change !![1-x,x;0,1+x]*!![1,x;0,1] = !![1,x;0,1]*!![1-x,x;0,1+x]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    ring_nf; simp [hx]
  · apply Subtype.ext
    change !![1-x,x;0,1+x]*!![1,0;-x,1] = !![1,0;-x,1]*!![1-x,x;0,1+x]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> simp [hx]
  · rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,upper_pow]
    apply Subtype.ext
    change !![1,1;0,1]*!![1-x,x;0,1+x] = !![1,_;0,1]*!![1-x,x;0,1+x]*!![1,1;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    ring_nf; simp [hx]

end CatLib.TranslationSpectrum
