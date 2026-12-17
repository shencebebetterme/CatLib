/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:47:40 +08:00
-/
module

public import Mathlib.Tactic

/-! # Characters of the fixed-action rank-four quotient

On the factor where the invertible generator acts by its fixed sign, the
products of the two remaining generators have coefficient two on the unit.
-/

@[expose] public section
namespace CatLib.RankFour

structure FixedQuotient where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  assoc : b^2+c^2 = 2+a*c+b*d

namespace FixedQuotient
variable (P : FixedQuotient) {F : Type*} [Field F]

structure Character (x y : F) : Prop where
  xx : x^2 = 2+P.a*x+P.b*y
  xy : x*y = P.b*x+P.c*y
  yy : y^2 = 2+P.c*x+P.d*y

def swap : FixedQuotient := ⟨P.d,P.c,P.b,P.a,by linear_combination P.assoc⟩

theorem Character.swap {x y : F} (h : P.Character x y) : P.swap.Character y x :=
  ⟨by simpa [FixedQuotient.swap,add_comm,add_left_comm,add_assoc] using h.yy,
   by simpa [FixedQuotient.swap,mul_comm,add_comm] using h.xy,
   by simpa [FixedQuotient.swap,add_comm,add_left_comm,add_assoc] using h.xx⟩

theorem Character.orthogonal {x y z w : F} (u : P.Character x y) (v : P.Character z w)
    (diff : x ≠ z ∨ y ≠ w) : 2+x*z+y*w = 0 := by
  rcases diff with dx | dy
  · apply (mul_eq_zero.mp (show (x-z)*(2+x*z+y*w) = 0 by
      linear_combination z*u.xx - x*v.xx + w*u.xy - y*v.xy)).resolve_left (sub_ne_zero.mpr dx)
  · apply (mul_eq_zero.mp (show (y-w)*(2+x*z+y*w) = 0 by
      linear_combination w*u.yy - y*v.yy + z*u.xy - x*v.xy)).resolve_left (sub_ne_zero.mpr dy)

private theorem first_cubic {x y : F} (h : P.Character x y) :
    x^3-((P.a:F)+P.c)*x^2+((P.a:F)*P.c-P.b^2-2)*x+2*P.c = 0 := by
  linear_combination (x-P.c)*h.xx+P.b*h.xy

variable [CharZero F]

private theorem complete_of_nonzero {x y z w : F} (u : P.Character x y) (v : P.Character z w)
    (diff : x ≠ z ∨ y ≠ w) (bn : P.b ≠ 0) :
    P.Character ((P.a:F)+P.c-x-z) ((P.b:F)+P.d-y-w) := by
  let X := (P.a:F)+P.c-x-z
  let Y := (P.b:F)+P.d-y-w
  have nz : (P.b:F) ≠ 0 := by exact_mod_cast bn
  have dx : x ≠ z := by
    rintro rfl
    have dy : y ≠ w := diff.resolve_left (fun eq => eq rfl)
    apply dy
    apply mul_left_cancel₀ nz
    linear_combination v.xx-u.xx
  have cu := first_cubic P u
  have cv := first_cubic P v
  have h := (mul_eq_zero.mp (show (x-z)*(x^2+x*z+z^2-((P.a:F)+P.c)*(x+z)+
      (P.a:F)*P.c-P.b^2-2) = 0 by linear_combination cu-cv)).resolve_left (sub_ne_zero.mpr dx)
  have ca : (P.b:F)^2+(P.c:F)^2 = 2+(P.a:F)*P.c+(P.b:F)*P.d := by exact_mod_cast P.assoc
  have root : X^3-((P.a:F)+P.c)*X^2+((P.a:F)*P.c-P.b^2-2)*X+2*P.c=0 := by
    dsimp [X]; linear_combination (((P.a:F)+P.c-x-z)-x)*h + cu
  have xx : X^2 = 2+P.a*X+P.b*Y := by
    dsimp [X,Y]; linear_combination 2*h-u.xx-v.xx+ca
  have xy : X*Y=P.b*X+P.c*Y := by
    apply mul_left_cancel₀ nz
    linear_combination root-(X-P.c)*xx
  have yy : Y^2=2+P.c*X+P.d*Y := by
    apply mul_left_cancel₀ nz
    linear_combination ((P.b:F)-Y)*xx+(X+P.c-P.a)*xy+Y*ca
  exact ⟨xx,xy,yy⟩

/-- Subtracting two distinct rows from the two multiplication traces gives
the remaining row, also when one of the mixed structure constants vanishes. -/
theorem complete {x y z w : F} (u : P.Character x y) (v : P.Character z w)
    (diff : x ≠ z ∨ y ≠ w) : P.Character ((P.a:F)+P.c-x-z) ((P.b:F)+P.d-y-w) := by
  by_cases b : P.b ≠ 0
  · exact complete_of_nonzero P u v diff b
  · have c : P.c ≠ 0 := by
      intro zero
      have eq := P.assoc
      simp [not_ne_iff.mp b,zero] at eq
    have h := complete_of_nonzero P.swap (u.swap P) (v.swap P) diff.symm c
    simpa [FixedQuotient.swap,add_comm,add_left_comm,add_assoc] using h.swap P.swap

/-- A conjugate pair with integral coordinate traces leaves an integral character. -/
theorem integer_character {x y z w : F} (u : P.Character x y) (v : P.Character z w)
    (diff : x ≠ z ∨ y ≠ w) {t s : ℤ} (tx : (t:F)=x+z) (sy : (s:F)=y+w) :
    ∃ r h : ℤ, P.Character (r:F) (h:F) := by
  refine ⟨P.a+P.c-t,P.b+P.d-s,?_⟩
  have first : ((P.a+P.c-t:ℤ):F) = (P.a:F)+P.c-x-z := by push_cast; rw [tx]; ring
  have second : ((P.b+P.d-s:ℤ):F) = (P.b:F)+P.d-y-w := by push_cast; rw [sy]; ring
  rw [first,second]
  exact P.complete u v diff

/-- The missing half of the reciprocal character sum is the contribution of
the character that sends the invertible generator to its opposite sign. -/
theorem reciprocal {x y z w r s : F} (u : P.Character x y) (v : P.Character z w)
    (h : P.Character r s) (uv : x≠z ∨ y≠w) (uh : x≠r ∨ y≠s) (vh : z≠r ∨ w≠s)
    (nu : 2+x^2+y^2 ≠ 0) (nv : 2+z^2+w^2 ≠ 0) (nh : 2+r^2+s^2 ≠ 0) :
    1/(2+x^2+y^2)+1/(2+z^2+w^2) = 1/2-1/(2+r^2+s^2) := by
  have a : x*z+y*w = -2 := by linear_combination u.orthogonal P v uv
  have b : x*r+y*s = -2 := by linear_combination u.orthogonal P h uh
  have c : z*r+w*s = -2 := by linear_combination v.orthogonal P h vh
  have gram : (x^2+y^2)*(z^2+w^2)*(r^2+s^2)+2*(x*z+y*w)*(x*r+y*s)*(z*r+w*s)
      -(x^2+y^2)*(z*r+w*s)^2-(z^2+w^2)*(x*r+y*s)^2-(r^2+s^2)*(x*z+y*w)^2=0 := by ring
  rw [a,b,c] at gram
  field_simp [nu,nv,nh]
  linear_combination -gram

end FixedQuotient
end CatLib.RankFour
