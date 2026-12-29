/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:13:53 +08:00
-/
module

public import CatLib.Classification.RankFive.Biquadratic.Signs

/-!
# Arithmetic constraints on the three Fourier magnitudes

Write the Fourier coefficients of the integral element as `a, −b, −c`
and those of the reciprocal dimensions as `−x, −y, z`. The translate
multiplicities give `2n = zc - yb` and `2m = xa - yb`. Keeping both
integers sharpens the final estimate in §6.3 of S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, p. 12.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Biquadratic
set_option maxHeartbeats 520000

/-- Positive nonsquare Fourier magnitudes squared, satisfying (6.3). -/
structure Squares (g r A u v w : ℕ) : Prop where
  first : ¬ IsSquare u
  second : ¬ IsSquare v
  third : ¬ IsSquare w
  product : IsSquare (u*v*w)
  left : u + 16*r^2 ≡ A^2 [MOD 4*g]
  middle : v + 16*r^2 ≡ A^2 [MOD 4*g]
  right : w + 16*r^2 ≡ A^2 [MOD 4*g]

/-- The ordered spectrum and the two integer translate constraints. -/
structure Spectrum (f g r A u v w : ℕ) (a b c : ℝ) : Prop where
  squares : Squares g r A u v w
  au : a^2 = u
  bv : b^2 = v
  cw : c^2 = w
  pos : 0 < a
  ab : a < b
  bc : b < c
  trace : b+c-a < A
  bound : gap f g A ≤ 708/1000*a + 578/1000*(c-b)
  integral : ∃ n m : ℕ, gap f g A - 2*n ≤ 708/1000*a ∧
      gap f g A - 2*m ≤ 578/1000*c ∧ 2*n*c ≤ (gap f g A - 2*m)*(c-b)

namespace Data
variable {f g r A : ℕ} {q α : Fin 4 → ℝ} (h : Data f g r A q α)
include h

theorem spectrum : ∃ (u v w : ℕ) (a b c : ℝ), Spectrum f g r A u v w a b c := by
  let a := coeff α 1
  let b := -coeff α 2
  let c := -coeff α 3
  let x := -coeff q 1
  let y := -coeff q 2
  let z := coeff q 3
  obtain ⟨ha,ab,bc,ht⟩ := h.signs
  have hb : 0 < b := ha.trans ab
  have hc : 0 < c := hb.trans bc
  obtain ⟨u,au,nu,cu⟩ := h.square 1 (by decide) ha.ne'
  obtain ⟨v,bv,nv,cv⟩ := h.square 2 (by decide) (neg_pos.mp hb).ne
  obtain ⟨w,cw,nw,cw'⟩ := h.square 3 (by decide) (neg_pos.mp hc).ne
  obtain ⟨t,prod⟩ := h.triple
  have prod' : IsSquare (u*v*w) := by
    refine ⟨t.natAbs,?_⟩
    have e := congrArg (fun x : ℝ => x^2) prod
    simp only [mul_pow,au,bv,cw] at e
    have z : ((u*v*w : ℕ) : ℤ) = t^2 := by exact_mod_cast e
    exact_mod_cast (show ((u*v*w : ℕ) : ℤ) = t.natAbs * (t.natAbs : ℤ) from by
      rw [z,← sq,Int.natCast_natAbs,sq_abs])
  obtain ⟨n,hn⟩ := h.n1
  obtain ⟨m,hm⟩ := h.n3
  have val : gap f g A = x*a - y*b + z*c := h.identity
  have first : z*c - y*b = 2*n := by
    simp only [y,z,c,b,coeff,Fin.sum_univ_four]
    linear_combination 2*hn
  have third : x*a - y*b = 2*m := by
    simp only [x,a,y,b,coeff,Fin.sum_univ_four]
    linear_combination 2*hm
  have left : x*a ≤ 708/1000*a :=
    mul_le_mul_of_nonneg_right ((neg_le_abs _).trans h.bound) ha.le
  have le : z ≤ y := by
    simp only [z,y,coeff,Fin.sum_univ_four]
    linarith only [h.order.1]
  have pair : 2*(n : ℝ) ≤ z*(c-b) := by
    linarith only [first,mul_le_mul_of_nonneg_right le hb.le]
  refine ⟨u,v,w,a,b,c,⟨nu,nv,nw,prod',cu,cv,cw'⟩,au,?_,?_,ha,ab,bc,ht,?_,n,m,?_,?_,?_⟩
  · rw [show b = -coeff α 2 from rfl,neg_sq,bv]
  · rw [show c = -coeff α 3 from rfl,neg_sq,cw]
  · have s : z*(c-b) ≤ 578/1000*(c-b) :=
      mul_le_mul_of_nonneg_right h.last_bound (sub_nonneg.mpr bc.le)
    linarith only [val,left,first,pair,s]
  · linarith only [val,left,first]
  · have t : z*c ≤ 578/1000*c := mul_le_mul_of_nonneg_right h.last_bound hc.le
    linarith only [val,third,t]
  · rw [show gap f g A - 2*m = z*c by linarith only [val,third]]
    linear_combination c * pair

end Data
end CatLib.RankFive.Biquadratic
