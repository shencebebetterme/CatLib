/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:40:43 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Symbols

/-! # A positive trivalent metric for the S′ associator

For the root with positive real and imaginary parts, the ratios of the
inverse entries to the conjugated forward entries lie in ℚ(√2). The
squared lengths are checked before taking any square roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime.Metric
open Symbols Symbols.Cycl
open scoped ComplexConjugate
set_option maxRecDepth 40000
set_option maxHeartbeats 1800000

def root : ℂ := (Real.sqrt 2 : ℂ) * (1 + Complex.I) / 2

theorem root_sq : root ^ 2 = Complex.I := by
  have e : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [root,div_pow,mul_pow,e]
  linear_combination Complex.I_sq / 2

theorem root_four : root ^ 4 = -1 := by
  rw [show (4:ℕ) = 2 * 2 from rfl,pow_mul,root_sq,Complex.I_sq]

theorem real_part : root - root ^ 3 = (Real.sqrt 2 : ℂ) := by
  rw [pow_succ,root_sq,root]
  linear_combination -(Real.sqrt 2 : ℂ) * Complex.I_sq / 2

theorem star_root : conj root = -root ^ 3 := by
  rw [pow_succ,root_sq,root]
  simp only [map_div₀,map_mul,Complex.conj_ofReal,map_add,map_one,Complex.conj_I,map_ofNat]
  linear_combination (Real.sqrt 2 : ℂ) * Complex.I_sq / 2

def reflect (p : Cycl) : Cycl := ⟨p.a,-p.d,-p.c,-p.b⟩

theorem reflect_eval (p : Cycl) : eval root (reflect p) = conj (eval root p) := by
  have r : conj (root ^ 3) = -root := by
    rw [pow_succ,root_sq,map_mul,Complex.conj_I,star_root,pow_succ,root_sq]
    linear_combination root * Complex.I_sq
  have s : conj (root ^ 2) = -(root ^ 2) := by rw [root_sq,Complex.conj_I]
  simp only [reflect,eval,Int.cast_neg,map_add,map_mul,map_intCast,star_root,r,s]
  ring

/-- Coordinates of the squared change of basis in 1, z, z², z³. -/
def weight (a b c : Label) : Cycl :=
  match a,b,c with
  | 1,1,0 => ⟨4,3,0,-3⟩
  | 1,2,3 | 2,1,3 | 2,3,0 | 3,2,0 => ⟨2,1,0,-1⟩
  | 1,3,2 | 3,1,2 => ⟨1,1,0,-1⟩
  | 2,2,1 | 2,2,2 | 2,2,3 | 2,3,3 | 3,2,3 => ⟨0,1,0,-1⟩
  | _,_,_ => ⟨1,0,0,0⟩

private theorem identity : ∀ a b c d x y,
    ((reflect (entry false a b c d x y)).mul (weight a b x)).mul (weight x c d) =
      ((entry true a b c d x y).mul (weight b c y)).mul (weight a y d) := by decide +kernel

theorem weighted (a b c d x y : Label) :
    conj (symbol root a b c d x y) * eval root (weight a b x) * eval root (weight x c d) =
      inverse root a b c d y x * eval root (weight b c y) * eval root (weight a y d) := by
  have h := congrArg (eval root) (identity a b c d x y)
  simp only [eval_mul root_four,reflect_eval] at h
  simp only [symbol,inverse,map_div₀,map_ofNat]
  linear_combination h / 2

end CatLib.RankFour.SPrime.Metric
