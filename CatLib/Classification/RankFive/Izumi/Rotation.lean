/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:28:55 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Orthogonal

/-! # A scalar-square constraint on harmonic symmetries -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Harmonic
open Matrix Coeff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def exchange : Mat := !![0,1;1,0]

def quarter : Mat := !![0,1;-1,0]

private theorem classify {a b c d : ℂ}
    (unit : a*a+b*b = 1) (perp : a*c+b*d = 0) (off : b*a+a*c = 0)
    (s : a*b = a*c) (t : a*a-b*b = a*d+b*c) :
    !![a,b;c,d] = (1:Mat) ∨ !![a,b;c,d] = (-1:Mat) ∨
    !![a,b;c,d] = quarter ∨ !![a,b;c,d] = -quarter := by
  by_cases n : a = 0
  · subst a
    have B : b^2 = 1 := by simpa [pow_two] using unit
    have nb : b ≠ 0 := fun e => by rw [e] at B; norm_num at B
    have D : d = 0 := (mul_eq_zero.mp (by simpa using perp : b*d=0)).resolve_left nb
    have C : c = -b := by
      apply mul_left_cancel₀ nb
      linear_combination -t
    subst c d
    rcases sq_eq_one_iff.mp B with rfl|rfl
    · right; right; left; rfl
    · right; right; right
      ext i j; fin_cases i <;> fin_cases j <;> simp [quarter]
  have B : b = 0 := by
    apply mul_left_cancel₀ n
    linear_combination (s+off)/2
  have C : c = 0 := by
    apply mul_left_cancel₀ n
    linear_combination (off-s)/2
  subst b c
  have D : d = a := by
    apply mul_left_cancel₀ n
    linear_combination -t
  subst d
  have A : a^2 = 1 := by simpa [pow_two] using unit
  rcases sq_eq_one_iff.mp A with rfl|rfl
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp
  · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Among the orthogonal symmetries, the square condition selects
exactly the four rotations through multiples of a quarter turn. -/
theorem form {U : Mat} (orth : U * Uᵀ = 1) (core : Preserves U 1)
    (sq : ∃ c : ℂ, (U * exchange) ^ 2 = c • (1 : Mat)) :
    U = 1 ∨ U = -1 ∨ U = quarter ∨ U = -quarter := by
  obtain ⟨x,sq⟩ := sq
  have a := congrFun (congrFun orth 0) 0
  have b := congrFun (congrFun orth 0) 1
  have c := congrFun (congrFun sq 0) 1
  have h := (harmonic_iff orth).mp core
  have s := h 0 0 0 0
  have t := h 0 0 0 1
  norm_num [pow_two,exchange,Matrix.mul_apply,Fin.sum_univ_two,quartic] at a b c s t
  have e : U = !![U 0 0,U 0 1;U 1 0,U 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [e]
  refine classify a b c ?_ ?_
  · linear_combination -s/2
  · linear_combination -t

end CatLib.IzumiXu.Harmonic
