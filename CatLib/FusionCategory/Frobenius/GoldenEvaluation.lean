/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:16:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GoldenMinor

/-! # Two evaluations of the compressed cyclic determinant -/
@[expose] public section
namespace CatLib.Frobenius.Tower.OrbitDegree.Golden
set_option maxHeartbeats 1800000

variable {R : Type*} [CommRing R]

theorem annihilate {l t X Y Z : R} {u v w a b c : Coeff}
    (poly : t^2 = 1+t) (zero : X = 0)
    (row : l*X = ev t a*X + ev t u*Y + ev t v*Z)
    (left : l*Y = ev t u*X + ev t b*Y + ev t w*Z)
    (right : l*Z = ev t v*X + ev t w*Y + ev t c*Z) :
    ev t (minor u v w b c) * Y = 0 ∧ ev t (minor u v w b c) * Z = 0 := by
  subst X
  simp only [mul_zero,zero_add] at row left right
  rw [ev_minor poly]
  have e : (ev t u*ev t b+ev t v*ev t w)*Y + (ev t u*ev t w+ev t v*ev t c)*Z = 0 := by
    linear_combination -ev t u * left - ev t v * right - l * row
  constructor
  · linear_combination -(ev t u * ev t w + ev t v * ev t c)*row - ev t v * e
  linear_combination (ev t u*ev t b+ev t v*ev t w)*row + ev t u * e

private theorem quad {σ : ℂ ≃ₐ[ℚ] ℂ} {a b c z : ℂ} (nz : a ≠ 0)
    (fa : σ a = a) (fb : σ b = b) (fc : σ c = c) (eq : a*z^2=b*z+c) : (σ^2) z = z := by
  have other := congrArg σ eq
  rw [map_mul,map_pow,map_add,map_mul,fa,fb,fc] at other
  have h : (σ z-z)*(a*(σ z+z)-b) = 0 := by linear_combination other-eq
  rw [pow_two,AlgEquiv.mul_apply]
  rcases mul_eq_zero.mp h with e|e
  · rw [sub_eq_zero.mp e,sub_eq_zero.mp e]
  have f := congrArg σ e
  rw [map_sub,map_mul,map_add,map_zero,fa,fb] at f
  apply mul_left_cancel₀ nz
  linear_combination f-e

theorem nonzero {l t X Y Z : ℂ} {u v w a b c : Coeff}
    (poly : t^2 = 1+t) (σ : ℂ ≃ₐ[ℚ] ℂ) (fix : σ t = t) (move : (σ^2) l ≠ l) (nx : X ≠ 0)
    (row : l*X = ev t a*X + ev t u*Y + ev t v*Z)
    (left : l*Y = ev t u*X + ev t b*Y + ev t w*Z)
    (right : l*Z = ev t v*X + ev t w*Y + ev t c*Z) :
    minor u v w b c ≠ (0,0) := by
  have ff (i : Coeff) : σ (ev t i) = ev t i := by simp [ev,fix]
  intro zero
  have e := (ev_minor poly u v w b c).symm
  rw [zero,show ev t (0,0) = 0 by simp [ev]] at e
  let s := ev t u ^ 2 + ev t v ^ 2
  let r := ev t u*ev t b+ev t v*ev t w
  let q := ev t u*ev t w+ev t v*ev t c
  have d0 : ev t u*q-ev t v*r = 0 := by unfold q r; linear_combination e
  have second : l*(ev t u*Y+ev t v*Z) = s*X+r*Y+q*Z := by
    unfold s r q
    linear_combination ev t u * left + ev t v * right
  apply move
  by_cases un : ev t u = 0
  · by_cases vn : ev t v = 0
    · have el : l = ev t a := mul_right_cancel₀ nx (by simpa [un,vn] using row)
      rw [el,pow_two,AlgEquiv.mul_apply,ff,ff]
    apply quad (b := ev t v*ev t a+q) (c := ev t v*s-q*ev t a) vn (ff _)
    · simp only [q,map_add,map_mul,ff]
    · simp only [q,s,map_add,map_sub,map_mul,map_pow,ff]
    apply mul_right_cancel₀ nx
    linear_combination (ev t v*l-q)*row + ev t v*second - Y*d0
  apply quad (b := ev t u*ev t a+r) (c := ev t u*s-r*ev t a) un (ff _)
  · simp only [r,map_add,map_mul,ff]
  · simp only [r,s,map_add,map_sub,map_mul,map_pow,ff]
  apply mul_right_cancel₀ nx
  linear_combination (ev t u*l-r)*row + ev t u*second + Z*d0

end CatLib.Frobenius.Tower.OrbitDegree.Golden
