/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Cubic.CyclotomicSigned
public import Mathlib.Tactic

/-! # Completing the two conjugate characters of a rank-three table -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open Polynomial Matrix
open scoped Matrix
variable {F : Type*} [Field F] [CharZero F] {k l m n : ℤ} {a b : Fin 3 → F}

/-- The cubic for the first coordinate of a character of a signed rank-three algebra. -/
def coordinateCubic (k l m : ℤ) : ℤ[X] := X^3-C (m+l)*X^2+C (m*l-k^2-1)*X+C l

theorem coordinateCubic_monic (k l m : ℤ) : (coordinateCubic k l m).Monic := by
  rw [show coordinateCubic k l m = X^3 + (-C (m+l)*X^2+C (m*l-k^2-1)*X+C l) by unfold coordinateCubic; ring]
  apply monic_X_pow_add
  compute_degree
  all_goals norm_num

omit [CharZero F] in
theorem SignedCharacter.coordinate_equation (h : SignedCharacter k l m n a) :
    a 1^3-((m:F)+l)*a 1^2+((m:F)*l-k^2-1)*a 1+l = 0 := by
  linear_combination (a 1-l)*h.xx + k*h.xy

omit [CharZero F] in
theorem SignedCharacter.coordinate_integral (h : SignedCharacter k l m n a) (i : Fin 3) : IsIntegral ℤ (a i) := by
  fin_cases i
  · change IsIntegral ℤ (a 0)
    rw [h.unit]; exact isIntegral_one
  · refine ⟨coordinateCubic k l m,coordinateCubic_monic _ _ _,?_⟩
    change aeval (a 1) (coordinateCubic k l m) = 0
    simpa [coordinateCubic] using h.coordinate_equation
  · have eq : a 2^3-((n:F)+k)*a 2^2+((n:F)*k-l^2-1)*a 2+k = 0 := by
      linear_combination (a 2-k)*h.yy+l*h.xy
    refine ⟨coordinateCubic l k n,coordinateCubic_monic _ _ _,?_⟩
    change aeval (a 2) (coordinateCubic l k n) = 0
    simpa [coordinateCubic] using eq

private theorem of_root {x : F} (hk : k ≠ 0) (assoc : k^2 + l^2 = k*n+l*m+1)
    (h : x^3-((m:F)+l)*x^2+((m:F)*l-k^2-1)*x+l = 0) :
    let y := (x^2-1-m*x)/k
    SignedCharacter k l m n ![1,x,y] := by
  let y := (x^2-1-m*x)/k
  have kn : (k:F) ≠ 0 := by exact_mod_cast hk
  have A : (k:F)^2+(l:F)^2=k*n+l*m+1 := by exact_mod_cast assoc
  have xx : x^2=1+m*x+k*y := by dsimp [y]; field_simp; ring
  have xy : x*y=k*x+l*y := by
    apply mul_left_cancel₀ kn
    dsimp only [y]
    field_simp
    linear_combination h
  have yy : y^2=1+l*x+n*y := by
    apply mul_left_cancel₀ kn
    linear_combination ((k:F)-y)*xx + (x+l-m)*xy + y*A
  exact ⟨rfl,xx,yy,xy⟩

/-- Trace subtraction gives the third first coordinate. The second coordinate
is forced by the first square relation when the mixed coefficient is nonzero.
This works for signed coefficients, including negative ones. -/
theorem SignedCharacter.third_character (ha : SignedCharacter k l m n a)
    (hb : SignedCharacter k l m n b) (diff : a 1 ≠ b 1)
    (hk : k ≠ 0) (assoc : k^2+l^2=k*n+l*m+1) :
    let x := (m:F)+l-a 1-b 1
    let y := (x^2-1-m*x)/k
    SignedCharacter k l m n ![1,x,y] := by
  let x := (m:F)+l-a 1-b 1
  have qa := ha.coordinate_equation
  have qb := hb.coordinate_equation
  have H : (a 1-b 1)*(a 1^2+a 1*b 1+b 1^2-((m:F)+l)*(a 1+b 1)+((m:F)*l-k^2-1)) = 0 := by
    linear_combination qa-qb
  have Q := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr diff)
  apply of_root hk assoc
  linear_combination (((m:F)+l-a 1-b 1)-a 1)*Q + qa

/-- When k is nonzero, a character is determined by its first coordinate. -/
theorem SignedCharacter.ne_first (ha : SignedCharacter k l m n a) (hb : SignedCharacter k l m n b)
    (hk : k ≠ 0) (diff : a ≠ b) : a 1 ≠ b 1 := by
  intro eq
  apply diff
  funext j
  fin_cases j
  · exact ha.unit.trans hb.unit.symm
  · exact eq
  · change a 2 = b 2
    apply mul_left_cancel₀ (by exact_mod_cast hk : (k:F) ≠ 0)
    linear_combination -ha.xx + hb.xx + (a 1+b 1-m)*eq

end CatLib.RankThree
