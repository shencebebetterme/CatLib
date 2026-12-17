/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:56:04 +08:00
-/
module

public import CatLib.Classification.RankFour.FixedQuadraticThree

/-! # The trace and norm at signed rational codegree three -/

@[expose] public section
namespace CatLib.RankFour.FixedQuotient
variable {F : Type*} [Field F]

private theorem three_normalized {P : FixedQuotient} {x y z w : F} (u : P.Character x y)
    (v : P.Character z w) (h : P.Character (0:F) (-1))
    (diff : x≠z ∨ y≠w) (orth : 2-y=0) (orth' : 2-w=0) :
    let E := 2+x^2+y^2
    let e := 2+z^2+w^2
    E+e=(P.a:F)^2+24 ∧ E*e=6*((P.a:F)^2+24) := by
  intro E e
  have y2 : y=2 := by linear_combination -orth
  have w2 : w=2 := by linear_combination -orth'
  subst y; subst w
  have ne := diff.resolve_right (fun h => h rfl)
  have b := h.xx
  norm_num at b
  have hx : x^2=6+P.a*x := by linear_combination u.xx+2*b
  have hz : z^2=6+P.a*z := by linear_combination v.xx+2*b
  have add := (mul_eq_zero.mp (show (x-z)*(x+z-P.a)=0 by linear_combination hx-hz)).resolve_left (sub_ne_zero.mpr ne)
  have mul : x*z = -6 := by linear_combination x*add-hx
  dsimp only [E,e]
  constructor
  · linear_combination hx+hz+P.a*add
  · calc
      _ = 36+6*(x^2+z^2)+(x*z)^2 := by ring
      _ = _ := by rw [mul];linear_combination 6*hx+6*hz+6*P.a*add

private theorem three_of_zero {P : FixedQuotient} {x y z w : F} {t : ℤ}
    (u : P.Character x y) (v : P.Character z w) (h : P.Character (0:F) (t:F))
    (diff : x≠z ∨ y≠w) (uh : x≠0 ∨ y≠t) (vh : z≠0 ∨ w≠t) (sign : t=1 ∨ t= -1) :
    let E := 2+x^2+y^2
    let e := 2+z^2+w^2
    E+e=(P.a:F)^2+24 ∧ E*e=6*((P.a:F)^2+24) := by
  have o := u.orthogonal P h uh
  have p := v.orthogonal P h vh
  rcases sign with rfl|rfl
  · let g := P.gauge 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have A : g.Character x (-y) := by simpa [g] using u.gauge (s:=1) (t:= -1) (Or.inl rfl) (Or.inr rfl)
    have B : g.Character z (-w) := by simpa [g] using v.gauge (s:=1) (t:= -1) (Or.inl rfl) (Or.inr rfl)
    have H : g.Character 0 (-1:F) := by simpa [g] using h.gauge (s:=1) (t:= -1) (Or.inl rfl) (Or.inr rfl)
    simpa [g,gauge] using three_normalized A B H (by simpa using diff)
      (by simpa using o) (by simpa using p)
  · exact three_normalized u v (by simpa using h) diff (by simpa [sub_eq_add_neg] using o)
      (by simpa [sub_eq_add_neg] using p)

/-- Every codegree-three rational character leaves a pair of signed dimensions
whose trace and norm are determined by a single integer coefficient. -/
theorem codegree_three_trace_norm {P : FixedQuotient} {x y z w : F} {r t : ℤ}
    (u : P.Character x y) (v : P.Character z w) (h : P.Character (r:F) (t:F))
    (diff : x≠z ∨ y≠w) (uh : x≠r ∨ y≠t) (vh : z≠r ∨ w≠t) (size : 2+r^2+t^2=3) :
    let E := 2+x^2+y^2
    let e := 2+z^2+w^2
    ∃ a : ℤ, E+e=(a:F)^2+24 ∧ E*e=6*((a:F)^2+24) := by
  intro E e
  have zero : r=0 ∨ t=0 := by
    by_contra! both
    nlinarith [sq_pos_of_ne_zero both.1,sq_pos_of_ne_zero both.2]
  rcases zero with rfl | rfl
  · have sign := sq_eq_one_iff.mp (show t^2=1 by nlinarith only [size])
    exact ⟨P.a,three_of_zero u v (by simpa using h) diff (by simpa using uh) (by simpa using vh) sign⟩
  · have sign := sq_eq_one_iff.mp (show r^2=1 by nlinarith only [size])
    have eq := three_of_zero (u.swap P) (v.swap P) (by simpa using h.swap P) diff.symm
      (by simpa using uh.symm) (by simpa using vh.symm) sign
    exact ⟨P.d,by simpa [E,e,swap,add_comm,add_left_comm,add_assoc] using eq⟩

end CatLib.RankFour.FixedQuotient
