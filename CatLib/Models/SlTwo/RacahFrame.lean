/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:56:26 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahRecurrence

/-! # Orienting a quantum tetrahedron for a fundamental pentagon

The triples `(a,b,x)`, `(x,z,e)`, `(b,z,t)`, `(a,t,e)` give four lower
bounds on the Racah sum. The level and three quadrilaterals give four
upper bounds. Ordering them according to `p = e ± 1` and `z = c ± 1`
makes the two summands shift one matched pair of bounds in each direction.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

/-- Four face half-perimeters `i,j,r,s` and four upper bounds `l,m,u,v`.
The last two pairs `(r,u)` and `(s,v)` are the ones that vary. -/
structure Frame where
  i : ℤ
  j : ℤ
  r : ℤ
  s : ℤ
  l : ℤ
  m : ℤ
  u : ℤ
  v : ℤ

/-- Standard order for `F(a,b,z;e)[x,t]`, before the two neighbor signs are chosen. -/
def base (k a b z e x t : ℤ) : Frame where
  i := (a+b+x)/2
  j := (x+z+e)/2
  r := (b+z+t)/2
  s := (a+t+e)/2
  l := k
  m := (a+b+z+e)/2
  u := (a+x+z+t)/2
  v := (b+x+e+t)/2

namespace Frame
variable (w : Frame)

/-- Shifting the third or fourth pair of bounds by one gives the two neighbors. -/
def down : Frame := { w with r := w.r-1, u := w.u-1 }
def up : Frame := { w with s := w.s+1, v := w.v+1 }

/-- Choose the orientation from the signs of `p-e` and `z-c`. -/
def orient (posP posZ : Bool) : Frame :=
  match posP, posZ with
  | true, true => w
  | false, false => ⟨w.i,w.j,w.s,w.r,w.l,w.m,w.v,w.u⟩
  | true, false => ⟨w.r,w.s,w.i,w.j,w.u,w.v,w.l,w.m⟩
  | false, true => ⟨w.r,w.s,w.j,w.i,w.u,w.v,w.m,w.l⟩

/-- Coefficient of the sum at `w.down`. -/
def U (k : ℕ) : ℝ := bracket k (w.l-w.r+1) * bracket k (w.m-w.r+1)
/-- Coefficient of the sum at `w.up`. -/
def V (k : ℕ) : ℝ := bracket k (w.v-w.i+1) * bracket k (w.v-w.j+1)
/-- The factors `M * T` give the numerator of the squared fundamental
coefficient with incoming labels `x,c,1` and output `e`. -/
def M (k : ℕ) : ℝ := bracket k (w.u-w.s)
def T (k : ℕ) : ℝ := bracket k (w.v-w.r+1)
/-- The remaining two factors of the squared neighbor coefficients. -/
def P (k : ℕ) : ℝ := bracket k (w.u-w.i) * bracket k (w.u-w.j)
def Q (k : ℕ) : ℝ := bracket k (w.l-w.s) * bracket k (w.m-w.s)

/-- The signed sum without its triangle factors. -/
def sum (k : ℕ) : ℝ := series k w.i w.j w.r w.s w.l w.m w.u w.v

end Frame

/-- The frame for the right hand side of the generator pentagon. -/
def frame (k : ℕ) (a b c e x p z t : Weight k) : Frame :=
  (base k a.val b.val z.val e.val x.val t.val).orient (decide (e < p)) (decide (c < z))

end CatLib.SlTwo.Racah
