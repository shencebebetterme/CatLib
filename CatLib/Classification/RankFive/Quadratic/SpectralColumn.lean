/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:05:54 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.ResidueBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real columns and integral moment equations

For a column on which the three remaining characters are real,
the two Perron nodes supply a point of the integral moment equation.
The normalizations allow repetitions among the rational codegrees.
-/

@[expose] public section
namespace CatLib.RankFive.Quadratic

/-- First four moments of a nonunit column. The Perron weights are
`p,q`, their entries are `X,Y`, and the other entries are `x,y,z`. -/
structure Column (s : Spectrum) (x y z : ℝ) where
  X : ℝ
  Y : ℝ
  p : ℝ
  q : ℝ
  n : ℤ
  b : ℤ
  hp : 0 < p
  hq : 0 < q
  hx : 0 < X
  hf : 0 < (s.f:ℝ)
  hg : 0 < (s.g:ℝ)
  hh : 0 < (s.h:ℝ)
  ne : X ≠ Y
  gap : (X-Y)^2 = s.c*(b:ℝ)^2
  mass : 1 - 1/(s.f:ℝ) - 1/(s.g:ℝ) - 1/(s.h:ℝ) = p+q
  first : -(x/s.f + y/s.g + z/s.h) = p*X+q*Y
  second : 1 - (x^2/s.f + y^2/s.g + z^2/s.h) = p*X^2+q*Y^2
  third : (n:ℝ) - (x^3/s.f + y^3/s.g + z^3/s.h) = p*X^3+q*Y^3

namespace Column

variable {s : Spectrum} {x y z : ℝ} {f h c : ℕ}

theorem small (w : Column s x y z) : x^2/s.f + y^2/s.g + z^2/s.h < 1 := by
  have a := mul_pos w.hp (sq_pos_of_pos w.hx)
  have b := mul_nonneg w.hq.le (sq_nonneg w.Y)
  linarith only [w.second,a,b]

private theorem scale (w : Column s x y z) (l : ℝ) (n : ℤ) {m : Moments}
    (pos : 0 < l) (len : 0 < m.L)
    (e₀ : (m.S:ℝ) = l*(1 - 1/(s.f:ℝ) - 1/(s.g:ℝ) - 1/(s.h:ℝ)))
    (e₁ : (m.A:ℝ) = l*(-(x/s.f + y/s.g + z/s.h)))
    (e₂ : (m.B:ℝ) = l*(1 - (x^2/s.f + y^2/s.g + z^2/s.h)))
    (e₃ : (m.L:ℝ)*n - m.C = l*((w.n:ℝ) - (x^3/s.f + y^3/s.g + z^3/s.h))) :
    m.Admits s.c := by
  refine Moments.admits m s.c (mul_pos pos w.hp) (mul_pos pos w.hq) len w.ne
    (n:=n) w.gap ?_ ?_ ?_ ?_
  · rw [e₀,w.mass,mul_add]
  · rw [e₁,w.first,mul_add,← mul_assoc,← mul_assoc]
  · rw [e₂,w.second,mul_add,← mul_assoc,← mul_assoc]
  · rw [e₃,w.third,mul_add,← mul_assoc,← mul_assoc]

theorem distinct {a b e : ℤ} (w : Column s a b e) : (s.column a b e).Admits s.c := by
  have hf := w.hf
  have hg := w.hg
  have hh := w.hh
  refine w.scale ((s.f:ℝ)*s.g*s.h) w.n (by positivity) ?_ ?_ ?_ ?_ ?_
  · change 0 < (s.f:ℤ)*s.g*s.h
    exact_mod_cast (show 0 < (s.f:ℝ)*s.g*s.h by positivity)
  all_goals simp only [Spectrum.column]
  all_goals push_cast
  all_goals field_simp

theorem pair {a t u : ℤ} (w : Column ⟨f,h,h,c⟩ a y z)
    (tv : (t:ℝ) = y+z) (uv : (u:ℝ) = y^2+z^2) :
    (pairColumn f h a t u).Admits c := by
  have hf : 0 < (f:ℝ) := w.hf
  have hh : 0 < (h:ℝ) := w.hh
  refine w.scale (2*(f:ℝ)*h) w.n (by positivity) ?_ ?_ ?_ ?_ ?_
  · change 0 < 2*(f:ℤ)*h
    exact_mod_cast (show 0 < 2*(f:ℝ)*h by positivity)
  all_goals simp only [pairColumn]
  all_goals push_cast [tv,uv]
  all_goals field_simp
  all_goals ring

theorem pair_exclusion {a t u : ℤ} (w : Column ⟨f,h,h,c⟩ a y z)
    (spec : (⟨f,h,h,c⟩ : Spectrum) ∈ pairCases) (sel : Selected f h a)
    (tv : (t:ℝ) = y+z) (uv : (u:ℝ) = y^2+z^2) (par : (t-u)%2 = 0) : False := by
  have hf : 0 < (f:ℝ) := w.hf
  have hh : 0 < (h:ℝ) := w.hh
  have small : (a:ℝ)^2/f + y^2/h + z^2/h < 1 := w.small
  apply pair_impossible spec _ sel _ _ _ par (w.pair tv uv)
  · have A : (a:ℝ)^2/f < 1 := by
      linarith only [small,div_nonneg (sq_nonneg y) hh.le,div_nonneg (sq_nonneg z) hh.le]
    exact_mod_cast (div_lt_one hf).mp A
  · exact_mod_cast (show (0:ℝ) ≤ u by rw [uv]; positivity)
  · have U : (u:ℝ)/h < 1 := by
      rw [uv,add_div]
      linarith only [small,div_nonneg (sq_nonneg (a:ℝ)) hf.le]
    exact_mod_cast (div_lt_one hh).mp U
  · exact_mod_cast (show (t:ℝ)^2 ≤ 2*u by rw [tv,uv]; nlinarith only [sq_nonneg (y-z)])

theorem triple {t u v : ℤ} (w : Column ⟨f,f,f,c⟩ x y z)
    (tv : (t:ℝ) = x+y+z) (uv : (u:ℝ) = x^2+y^2+z^2)
    (vv : (v:ℝ) = x^3+y^3+z^3) :
    (tripleColumn f t u).Admits c := by
  have hf : 0 < (f:ℝ) := w.hf
  refine w.scale (f:ℝ) (f*w.n-v) hf (by exact Int.one_pos) ?_ ?_ ?_ ?_
  all_goals simp only [tripleColumn]
  all_goals push_cast [tv,uv,vv]
  all_goals field_simp
  all_goals ring

theorem triple_exclusion {t u v : ℤ} (w : Column ⟨f,f,f,c⟩ x y z)
    (spec : (⟨f,f,f,c⟩ : Spectrum) ∈ tripleCases)
    (tv : (t:ℝ) = x+y+z) (uv : (u:ℝ) = x^2+y^2+z^2)
    (vv : (v:ℝ) = x^3+y^3+z^3) (par : (t-u)%2 = 0) : False := by
  have hf : 0 < (f:ℝ) := w.hf
  apply triple_impossible spec _ _ _ par (w.triple tv uv vv)
  · exact_mod_cast (show (0:ℝ) ≤ u by rw [uv]; positivity)
  · have U : (u:ℝ)/f < 1 := by rw [uv,add_div,add_div]; exact w.small
    exact_mod_cast (div_lt_one hf).mp U
  · exact_mod_cast (show (t:ℝ)^2 ≤ 3*u by
      rw [tv,uv]
      nlinarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)])

end Column
end CatLib.RankFive.Quadratic
