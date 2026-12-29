/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:07:22 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.ChangeBasis

/-! # Standard basis and block parameters

The third involution is forced by its two anticommutation relations.
Its lower-left entry supplies one of the two independent Galois choices.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6.Coordinates
open Matrix

structure Standard (s : Coordinates) : Prop extends Base s where
  diagonal : s.A = signMatrix
  flip : s.F = swapMatrix

structure Normal (s : Coordinates) : Prop extends Standard s where
  offDiagonal : s.M 0 2 = 1

def third (b : ℂ) : Two := !![0,-b; b,0]

/-- Values of every block involving the invertible object. -/
structure Small (s : Coordinates) (b : ℂ) : Prop extends Scalars s where
  sign : s.yxy = -1
  diagonal : s.A = signMatrix
  flip : s.F = swapMatrix
  skew : s.B = third b

variable {s : Coordinates}

private theorem skew {B : Two} (a : B * signMatrix = -(signMatrix * B))
    (f : B * swapMatrix = -(swapMatrix * B)) : B = third (B 1 0) := by
  have u := congrFun (congrFun a 0) 0
  have v := congrFun (congrFun a 1) 1
  have w := congrFun (congrFun f 0) 0
  simp only [Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_two] at u v w
  simp [signMatrix,swapMatrix] at u v w
  ext i j
  fin_cases i <;> fin_cases j
  · change B 0 0 = 0
    linear_combination u / 2
  · exact w
  · rfl
  · change B 1 1 = 0
    linear_combination -v / 2

theorem Standard.small (h : s.Standard) (P : s.Pentagon) (m : IsUnit s.M)
    (nz : s.M 0 0 ≠ 0) : s.Small (s.B 1 0) := by
  have t := P.scalars h.toBase nz
  have g := P.sign t m
  refine ⟨t,g,h.diagonal,h.flip,skew ?_ ?_⟩
  · rw [← h.diagonal]
    exact P.AB g
  · rw [← h.flip]
    exact P.FB g

theorem Small.square {b : ℂ} (h : s.Small b) (P : s.Pentagon) : b ^ 2 = -1 := by
  have a := congrFun (congrFun (P.B_sq h.toScalars) 0) 0
  simp [h.skew,third,Matrix.mul_apply,Fin.sum_univ_two] at a
  rw [pow_two]
  linear_combination -a

def cubeZero (b c : ℂ) : Two := !![c,c; b*c,-(b*c)]
def cubeOne (b c : ℂ) : Two := !![b*c,-(b*c); c,c]

/-- The six-channel block in terms of its five free entries after imposing
the linear pentagons. -/
def cubeTwo (b p x w y z : ℂ) : Six := !![
  p,p,x,x,x,-x;
  p,-p,x,x,-x,x;
  w,w,y,z,y,-z;
  b*w,b*w,b*z,b*y,b*z,-(b*y);
  b*w,-(b*w),b*y,b*z,-(b*y),b*z;
  w,-w,z,y,-z,y]

def family (b p c x w y z : ℂ) : Coordinates where
  yyy := 1
  yyx := 1
  yxy := -1
  yxx₀ := 1
  yxx₁ := 1
  xyy := 1
  xyx₀ := 1
  xyx₁ := -1
  xxy₀ := 1
  xxy₁ := 1
  F := swapMatrix
  A := signMatrix
  B := third b
  D := cubeZero b c
  E := cubeOne b c
  M := cubeTwo b p x w y z

end CatLib.EvenE6.Coordinates
