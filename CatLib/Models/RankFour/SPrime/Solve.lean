/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:00:30 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Equations

/-! # Solving the S′ pentagon equations

Only the vacuum coefficient and the mixed fourth root are known to be
nonzero at the outset. The two pentagons with left sides zero and one
exclude a vanishing gauge parameter. After this exclusion the remaining
system becomes triangular over a primitive eighth root.
-/

@[expose] public section
namespace CatLib.RankFour.SPrime.Equations
variable {q : Coefficients} (p : Equations q)
include p

theorem b_ne : q.b ≠ 0 := by
  intro h
  simpa [h] using p.fourth

theorem t_ne : q.t ≠ 0 := by
  apply left_ne_zero_of_mul (b := q.e)
  rw [← p.p222322102]
  exact mul_ne_zero p.b_ne p.vacuum

theorem e_ne : q.e ≠ 0 := by
  apply right_ne_zero_of_mul (a := q.t)
  rw [← p.p222322102]
  exact mul_ne_zero p.b_ne p.vacuum

theorem s_eq : q.s = q.b * q.e := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 p.b_ne) p.t_ne)
  linear_combination -p.p222331321 + q.b^3 * p.p222322102 - q.x * p.fourth

theorem r_eq : q.r = q.s^2 * q.w := by
  apply mul_left_cancel₀ p.t_ne
  linear_combination p.p233332033

theorem j_eq : q.j = q.e * q.s^2 := by
  apply mul_left_cancel₀ p.t_ne
  linear_combination p.p233332031 + q.s^2 * p.p222322102

theorem mixed : q.j * q.e^3 = q.b := by
  apply mul_left_cancel₀ p.vacuum
  linear_combination -p.p222321330

theorem sixth : q.b * q.e^6 = 1 := by
  apply mul_left_cancel₀ p.b_ne
  have h := p.mixed
  rw [p.j_eq,p.s_eq] at h
  linear_combination h

theorem u_eq : q.u = q.b^2 * q.e * q.w := by
  apply mul_left_cancel₀ p.t_ne
  linear_combination p.p222322122

theorem u_ne : q.u ≠ 0 := by
  intro h
  have e := p.p222201323
  simp only [h,mul_zero,add_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 p.vacuum) (pow_ne_zero 2 p.e_ne) e.symm

theorem product : q.h * q.v = q.b^2 * q.e - q.u^2 := by
  have h := p.p223312322
  rw [p.s_eq] at h
  apply mul_left_cancel₀ p.e_ne
  linear_combination -h - q.e * q.h * q.v * p.fourth

/-- The residual freedom really is a choice of basis. Neither factor in
the product can vanish, even before the final gauge change. -/
theorem product_ne : q.h * q.v ≠ 0 := by
  intro h
  have k := p.p222322333
  rw [p.mixed] at k
  have ub : q.b^2 * q.u = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero p.b_ne (pow_ne_zero 2 p.u_ne))
    linear_combination -k - q.w * h - q.b^2 * q.u^3 * p.mixed
  have u : q.u = q.b^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 p.b_ne)
    linear_combination ub - p.fourth
  have e : q.e = q.b^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 p.b_ne)
    have hv := p.product
    rw [h,u] at hv
    linear_combination -hv
  have b : q.b = 1 := by
    have v : q.e ^ 2 = 1 := by rw [e,← pow_mul]; exact p.fourth
    have a : q.e ^ 6 = 1 := by rw [show 6 = 2*3 by rfl, pow_mul, v, one_pow]
    simpa only [a,mul_one] using p.sixth
  rw [b,one_pow] at e
  have s : q.s = 1 := by simp [p.s_eq,e,b]
  have j : q.j = 1 := by simp [p.j_eq,e,s]
  have t : q.t = q.x := by simpa [e,b] using p.p222322102.symm
  have h₀ := p.p222201323
  have h₁ := p.p222311302
  rw [u,t,b,e,s,j] at h₀
  rw [t,b,e,s,j] at h₁
  exact zero_ne_one (by linear_combination h₀ - h₁)

theorem h_ne : q.h ≠ 0 := left_ne_zero_of_mul p.product_ne

theorem b_eq : q.b = q.e^2 := by
  have a := p.p232232123
  rw [p.s_eq] at a
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero p.b_ne p.vacuum) p.h_ne)
  linear_combination -a + q.b * q.h * p.p222322102

theorem u_neg : q.u = -(q.e * q.w) := by
  have a := p.p223313322
  rw [p.s_eq] at a
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero p.h_ne (pow_ne_zero 2 p.b_ne)) p.e_ne)
  linear_combination -a

theorem b_square : q.b^2 = -1 := by
  have ew : q.e * q.w ≠ 0 := fun h => p.u_ne (by rw [p.u_neg,h,neg_zero])
  apply mul_right_cancel₀ ew
  linear_combination -p.u_eq + p.u_neg

/-- The phase is a primitive eighth root. -/
theorem phase : q.e^4 = -1 := by
  have v := p.b_square
  rw [p.b_eq,← pow_mul] at v
  exact v

theorem t_eq : q.t = q.e * q.x := by
  apply mul_right_cancel₀ p.e_ne
  rw [← p.p222322102,p.b_eq]
  ring

private theorem st : q.s * q.e^3 = -q.e^2 := by
  rw [p.s_eq,p.b_eq]
  linear_combination q.e^2 * p.phase

private theorem jt : q.t * q.j * q.e^3 = q.x * q.e^3 := by
  rw [mul_assoc,p.mixed,p.t_eq,p.b_eq]
  ring

theorem x_eq : q.x = (q.e - 1) * q.u := by
  have h := p.p222201323
  rw [p.b_square] at h
  apply mul_left_cancel₀ (mul_ne_zero p.vacuum (pow_ne_zero 2 p.e_ne))
  linear_combination -h + q.u * p.jt + q.x * q.u * p.st

theorem w_eq : 2 * q.w = (1 - q.e^2) * (q.e - 1) := by
  have aux : q.x = q.w * q.u - q.e * q.u^2 := by
    apply mul_left_cancel₀ (mul_ne_zero p.vacuum (pow_ne_zero 2 p.e_ne))
    linear_combination -p.p222221323 - q.u^2 * p.jt - q.x * q.w * q.u * p.st
  have d : (1 + q.e^2) * q.w = q.e - 1 := by
    apply mul_right_cancel₀ p.u_ne
    linear_combination p.x_eq - aux + q.e * q.u * p.u_neg
  linear_combination (1 - q.e^2) * d + q.w * p.phase

/-- Two choices with the same phase differ only in their last gauge
coordinate. Fixing that coordinate makes all eleven coefficients unique. -/
theorem unique {q' : Coefficients} (p' : Equations q')
    (e : q.e = q'.e) (h : q.h = q'.h) : q = q' := by
  have b : q.b = q'.b := by rw [p.b_eq,p'.b_eq,e]
  have w : q.w = q'.w := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    rw [p.w_eq,p'.w_eq,e]
  have u : q.u = q'.u := by rw [p.u_neg,p'.u_neg,e,w]
  have x : q.x = q'.x := by rw [p.x_eq,p'.x_eq,e,u]
  have t : q.t = q'.t := by rw [p.t_eq,p'.t_eq,e,x]
  have s : q.s = q'.s := by rw [p.s_eq,p'.s_eq,b,e]
  have j : q.j = q'.j := by rw [p.j_eq,p'.j_eq,e,s]
  have r : q.r = q'.r := by rw [p.r_eq,p'.r_eq,s,w]
  have v : q.v = q'.v := by
    apply mul_left_cancel₀ p.h_ne
    rw [p.product,h,p'.product,b,e,u]
  cases q
  cases q'
  congr

end CatLib.RankFour.SPrime.Equations
