/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:15:47 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Residual

/-! # Uniqueness in the eight residual coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {t z a b c d e f g h : ℂ}

/-- The quadrics force all but one of the coordinates. No complex
conjugation, positivity or choice of a Hermitian form is involved. -/
theorem Balance.rigid (q : Balance t z a b c d e f g h)
    (mass : t ^ 2 = 3 + 6*t) (χ : Cubic z) :
    Balanced t z a b c d e f g h := by
  have nz := χ.ne_zero
  unfold Cubic at χ
  have r : 3*t+1 ≠ 0 := by
    intro p
    have v : t = -1 / 3 := by linear_combination p / 3
    rw [v] at mass
    norm_num at mass
  have s : 7*t+3 ≠ 0 := by
    intro p
    have v : t = -3 / 7 := by linear_combination p / 7
    rw [v] at mass
    norm_num at mass
  have v : 3*a+1-z ≠ 0 := by
    intro p
    apply r
    have p' : (3*a+1)^2+(3*a+1)+1 = 0 := by
      rw [sub_eq_zero.mp p]
      linear_combination χ
    linear_combination 3*q.square - 2*p'/3
  have B := (mul_eq_zero.mp q.left).resolve_left v
  have C := (mul_eq_zero.mp q.right).resolve_left v
  have T := q.trace
  simp only [B,zero_mul,mul_zero,zero_add] at T
  have u : (3+6*z)*a+2+3*z ≠ 0 := by
    intro p
    apply r
    linear_combination 2*p - 3*T
  have E : e = 0 := (mul_eq_zero.mp (by simpa only [B,zero_mul,add_zero] using q.upper :
      ((3+6*z)*a+2+3*z) * e = 0)).resolve_left u
  have G : g = 0 := (mul_eq_zero.mp (by simpa only [C,zero_mul,add_zero] using q.lower :
      ((3+6*z)*a+2+3*z) * g = 0)).resolve_left u
  have mid := q.middle
  simp only [E,mul_zero,zero_mul,add_zero] at mid
  have D : 2*d + (1+3*z)*a + 1+2*z = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination 2*mid + ((3*a+2)^2-(1+2*a))*χ - (3*z+8)*q.square/2 + z*T/2
  have out := q.outer
  simp only [B,zero_mul,add_zero] at out
  have F : 4*f*h + z*(7*t+3) = 0 := by
    linear_combination 4*out + 2*mid + 2*(1+2*a)*χ - z*T
  exact ⟨sub_eq_zero.mp T,B,C,D,E,G,F,fun n =>
    mul_ne_zero nz s (by simpa [n] using F)⟩

theorem Balanced.equal_coordinates
    {a' b' c' d' e' f' g' h' : ℂ} (p : Balanced t z a b c d e f g h)
    (q : Balanced t z a' b' c' d' e' f' g' h') (χ : Cubic z) (F : f = f') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' ∧ g=g' ∧ h=h' := by
  have u : 1 + 2*z ≠ 0 := by
    intro w
    have v : z = -1 / 2 := by linear_combination w/2
    rw [v] at χ
    norm_num [Cubic] at χ
  have A : a = a' := by
    apply mul_left_cancel₀ u
    linear_combination (p.trace - q.trace)/2
  have D : d = d' := by
    have m := p.middle
    rw [A] at m
    linear_combination (m-q.middle)/2
  have H : h = h' := by
    apply mul_left_cancel₀ p.nonzero
    have m := q.product
    rw [← F] at m
    linear_combination (p.product-m)/4
  exact ⟨A,p.left.trans q.left.symm,p.right.trans q.right.symm,D,
    p.upper.trans q.upper.symm,F,p.lower.trans q.lower.symm,H⟩

end CatLib.IzumiXu.Classification.Double
