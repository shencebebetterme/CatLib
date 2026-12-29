/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:52:47 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Gauge

/-! # S′ associators at the four primitive eighth roots

All coefficients lie in one half of the integral span of
`1,z,z²,z³` for `z⁴ = -1`. Reducing powers before evaluation permits
one finite verification of the pentagon and both inverses for all four
roots. The label order is `1,g,X,X*`. Rows and columns inside a block
use increasing intermediate labels.
-/

@[expose] public section
namespace CatLib.RankFour.SPrime

abbrev Phase := {z : ℂ // z ^ 4 = -1}

namespace Symbols

/-- Coefficients in the power basis modulo `z⁴+1`. -/
structure Cycl where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Cycl

def add (p q : Cycl) : Cycl := ⟨p.a + q.a,p.b + q.b,p.c + q.c,p.d + q.d⟩

def mul (p q : Cycl) : Cycl :=
  ⟨p.a*q.a - p.b*q.d - p.c*q.c - p.d*q.b,
   p.a*q.b + p.b*q.a - p.c*q.d - p.d*q.c,
   p.a*q.c + p.b*q.b + p.c*q.a - p.d*q.d,
   p.a*q.d + p.b*q.c + p.c*q.b + p.d*q.a⟩

noncomputable def eval (z : ℂ) (p : Cycl) : ℂ :=
  p.a + p.b*z + p.c*z^2 + p.d*z^3

theorem eval_add (z : ℂ) (p q : Cycl) : eval z (p.add q) = eval z p + eval z q := by
  simp only [eval, add, Int.cast_add]
  ring

theorem eval_mul {z : ℂ} (hz : z ^ 4 = -1) (p q : Cycl) :
    eval z (p.mul q) = eval z p * eval z q := by
  simp only [mul, eval, Int.cast_add, Int.cast_mul, Int.cast_sub]
  linear_combination -((p.b : ℂ)*q.d + p.c*q.c + p.d*q.b +
    (p.c*q.d + p.d*q.c)*z + p.d*q.d*z^2) * hz

def Check (p : Cycl) (f : Label → Cycl) : Prop :=
  p = ((f 0).add (f 1)).add ((f 2).add (f 3))

instance (p : Cycl) (f : Label → Cycl) : Decidable (Check p f) := by
  unfold Check
  infer_instance

theorem Check.eval_eq {p : Cycl} {f : Label → Cycl} (h : Check p f) (z : ℂ) :
    eval z p = ∑ i, eval z (f i) := by
  unfold Check at h
  rw [h,Fin.sum_univ_four,eval_add,eval_add,eval_add,add_assoc _ (eval z (f 2))]

end Cycl

open Cycl

/-- The coefficients in one-dimensional blocks are powers of `z`.
The reverse coefficients replace `z` with `-z³`. -/
def scalar (a b c d : Label) : Cycl :=
  match a,b,c,d with
  | 1,1,1,1 | 1,1,3,3 | 1,3,1,3 | 1,3,2,1 | 1,3,2,3 | 1,3,3,3
  | 2,1,3,1 | 2,1,3,3 | 3,1,1,3 | 3,1,2,1 | 3,1,2,3 | 3,1,3,0
  | 3,1,3,2 | 3,1,3,3 | 3,3,1,3 => ⟨-2,0,0,0⟩
  | 2,2,1,0 | 2,2,1,2 | 2,3,1,1 | 2,3,1,3 | 3,3,1,0 | 3,3,1,2 => ⟨0,0,2,0⟩
  | 2,2,2,0 | 2,3,2,1 | 3,3,2,0 => ⟨0,0,0,-2⟩
  | 2,2,2,1 | 2,2,3,0 | 2,2,3,1 | 2,3,2,0 | 2,3,3,0 | 3,2,2,0
  | 3,2,3,0 | 3,2,3,1 | 3,3,3,1 => ⟨0,-2,0,0⟩
  | 2,3,3,1 | 3,3,2,1 | 3,3,3,0 => ⟨0,2,0,0⟩
  | 3,2,1,1 | 3,2,1,3 => ⟨0,0,-2,0⟩
  | 3,2,2,1 => ⟨0,0,0,2⟩
  | _,_,_,_ => ⟨2,0,0,0⟩

def block2 (i j : Label) (a b c d : Cycl) : Cycl :=
  if i = 2 then if j = 2 then a else b else if j = 2 then c else d

def block3 (i j : Label) (a b c d e f g h k : Cycl) : Cycl :=
  if i = 2 then if j = 2 then e else if j = 3 then f else d
  else if i = 3 then if j = 2 then h else if j = 3 then k else g
  else if j = 2 then b else if j = 3 then c else a

/-- Twice a forward or inverse coefficient. Both tables use `x` for
the intermediate label on the left and `y` for the one on the right. -/
def entry (back : Bool) (a b c d x y : Label) : Cycl :=
  if allows a b x ∧ allows x c d ∧ allows b c y ∧ allows a y d then
    match a,b,c,d with
    | 2,2,2,2 =>
      if back then block2 x y
        ⟨1,-1,-1,1⟩ ⟨0,0,0,2⟩
        ⟨0,1,0,1⟩ ⟨-1,1,-1,1⟩
      else block2 x y
        ⟨1,-1,1,1⟩ ⟨-1,0,-1,0⟩
        ⟨0,0,-2,0⟩ ⟨-1,-1,1,-1⟩
    | 2,2,2,3 =>
      if back then block3 x y
        ⟨2,0,-2,2⟩ ⟨0,-2,0,0⟩ ⟨-2,0,0,0⟩
        ⟨-2,2,0,-2⟩ ⟨1,1,-1,1⟩ ⟨1,-1,1,1⟩
        ⟨2,0,-2,2⟩ ⟨1,-1,1,1⟩ ⟨-1,1,-1,-1⟩
      else block3 x y
        ⟨2,-2,2,0⟩ ⟨-2,0,2,-2⟩ ⟨2,-2,0,2⟩
        ⟨2,0,0,0⟩ ⟨1,-1,1,-1⟩ ⟨1,-1,-1,1⟩
        ⟨0,2,0,0⟩ ⟨1,-1,-1,1⟩ ⟨-1,1,1,-1⟩
    | 2,2,3,2 =>
      if back then block3 x y
        ⟨-2,2,-2,0⟩ ⟨0,0,2,0⟩ ⟨0,0,0,2⟩
        ⟨-2,2,0,-2⟩ ⟨1,-1,1,1⟩ ⟨1,1,-1,1⟩
        ⟨-2,2,-2,0⟩ ⟨-1,-1,1,-1⟩ ⟨1,1,-1,1⟩
      else block3 x y
        ⟨-2,0,2,-2⟩ ⟨0,-2,2,-2⟩ ⟨-2,2,-2,0⟩
        ⟨2,0,0,0⟩ ⟨1,-1,-1,1⟩ ⟨1,-1,1,-1⟩
        ⟨0,0,0,2⟩ ⟨-1,1,-1,1⟩ ⟨1,-1,1,-1⟩
    | 2,2,3,3 =>
      if back then block2 x y
        ⟨0,0,0,-2⟩ ⟨1,-1,-1,1⟩
        ⟨1,-1,-1,1⟩ ⟨0,1,0,-1⟩
      else block2 x y
        ⟨1,0,1,0⟩ ⟨1,-1,1,1⟩
        ⟨1,-1,1,1⟩ ⟨2,0,0,0⟩
    | 2,3,2,2 =>
      if back then block3 x y
        ⟨2,0,-2,2⟩ ⟨-2,0,0,0⟩ ⟨0,-2,0,0⟩
        ⟨2,0,-2,2⟩ ⟨-1,1,-1,-1⟩ ⟨1,-1,1,1⟩
        ⟨-2,2,0,-2⟩ ⟨1,-1,1,1⟩ ⟨1,1,-1,1⟩
      else block3 x y
        ⟨2,-2,2,0⟩ ⟨2,-2,0,2⟩ ⟨-2,0,2,-2⟩
        ⟨0,2,0,0⟩ ⟨-1,1,1,-1⟩ ⟨1,-1,-1,1⟩
        ⟨2,0,0,0⟩ ⟨1,-1,-1,1⟩ ⟨1,-1,1,-1⟩
    | 2,3,2,3 =>
      if back then block2 x y
        ⟨-1,1,-1,1⟩ ⟨0,-1,0,-1⟩
        ⟨0,0,0,-2⟩ ⟨1,-1,-1,1⟩
      else block2 x y
        ⟨-1,-1,1,-1⟩ ⟨0,0,2,0⟩
        ⟨1,0,1,0⟩ ⟨1,-1,1,1⟩
    | 2,3,3,2 =>
      if back then block2 x y
        ⟨0,1,0,-1⟩ ⟨1,-1,-1,1⟩
        ⟨1,-1,-1,1⟩ ⟨0,0,0,-2⟩
      else block2 x y
        ⟨2,0,0,0⟩ ⟨1,-1,1,1⟩
        ⟨1,-1,1,1⟩ ⟨1,0,1,0⟩
    | 2,3,3,3 =>
      if back then block3 x y
        ⟨2,-2,2,0⟩ ⟨0,0,0,2⟩ ⟨0,0,-2,0⟩
        ⟨2,-2,2,0⟩ ⟨1,1,-1,1⟩ ⟨1,1,-1,1⟩
        ⟨-2,2,0,-2⟩ ⟨-1,-1,1,-1⟩ ⟨1,-1,1,1⟩
      else block3 x y
        ⟨2,0,-2,2⟩ ⟨-2,2,-2,0⟩ ⟨0,2,-2,2⟩
        ⟨0,0,0,-2⟩ ⟨1,-1,1,-1⟩ ⟨1,-1,1,-1⟩
        ⟨2,0,0,0⟩ ⟨-1,1,-1,1⟩ ⟨1,-1,-1,1⟩
    | 3,2,2,2 =>
      if back then block3 x y
        ⟨2,0,-2,2⟩ ⟨0,-2,0,0⟩ ⟨-2,0,0,0⟩
        ⟨2,0,-2,2⟩ ⟨1,-1,1,1⟩ ⟨-1,1,-1,-1⟩
        ⟨-2,2,0,-2⟩ ⟨1,1,-1,1⟩ ⟨1,-1,1,1⟩
      else block3 x y
        ⟨2,-2,2,0⟩ ⟨-2,0,2,-2⟩ ⟨2,-2,0,2⟩
        ⟨0,2,0,0⟩ ⟨1,-1,-1,1⟩ ⟨-1,1,1,-1⟩
        ⟨2,0,0,0⟩ ⟨1,-1,1,-1⟩ ⟨1,-1,-1,1⟩
    | 3,2,2,3 =>
      if back then block2 x y
        ⟨0,-1,0,-1⟩ ⟨1,-1,1,-1⟩
        ⟨1,-1,-1,1⟩ ⟨0,0,0,2⟩
      else block2 x y
        ⟨0,0,2,0⟩ ⟨1,1,-1,1⟩
        ⟨1,-1,1,1⟩ ⟨-1,0,-1,0⟩
    | 3,2,3,2 =>
      if back then block2 x y
        ⟨1,-1,-1,1⟩ ⟨0,1,0,-1⟩
        ⟨0,0,0,-2⟩ ⟨1,-1,-1,1⟩
      else block2 x y
        ⟨1,-1,1,1⟩ ⟨2,0,0,0⟩
        ⟨1,0,1,0⟩ ⟨1,-1,1,1⟩
    | 3,2,3,3 =>
      if back then block3 x y
        ⟨2,-2,2,0⟩ ⟨0,0,-2,0⟩ ⟨0,0,0,-2⟩
        ⟨2,-2,2,0⟩ ⟨1,1,-1,1⟩ ⟨-1,-1,1,-1⟩
        ⟨-2,2,0,-2⟩ ⟨1,-1,1,1⟩ ⟨1,1,-1,1⟩
      else block3 x y
        ⟨2,0,-2,2⟩ ⟨0,2,-2,2⟩ ⟨2,-2,2,0⟩
        ⟨0,0,0,-2⟩ ⟨1,-1,1,-1⟩ ⟨-1,1,-1,1⟩
        ⟨2,0,0,0⟩ ⟨1,-1,-1,1⟩ ⟨1,-1,1,-1⟩
    | 3,3,2,2 =>
      if back then block2 x y
        ⟨0,0,0,-2⟩ ⟨1,-1,-1,1⟩
        ⟨-1,1,-1,1⟩ ⟨0,-1,0,-1⟩
      else block2 x y
        ⟨1,0,1,0⟩ ⟨1,-1,1,1⟩
        ⟨-1,-1,1,-1⟩ ⟨0,0,2,0⟩
    | 3,3,2,3 =>
      if back then block3 x y
        ⟨2,0,-2,2⟩ ⟨-2,0,0,0⟩ ⟨0,-2,0,0⟩
        ⟨2,-2,0,2⟩ ⟨-1,1,-1,-1⟩ ⟨-1,-1,1,-1⟩
        ⟨2,0,-2,2⟩ ⟨-1,1,-1,-1⟩ ⟨1,-1,1,1⟩
      else block3 x y
        ⟨2,-2,2,0⟩ ⟨2,-2,0,2⟩ ⟨-2,0,2,-2⟩
        ⟨-2,0,0,0⟩ ⟨-1,1,1,-1⟩ ⟨-1,1,-1,1⟩
        ⟨0,2,0,0⟩ ⟨-1,1,1,-1⟩ ⟨1,-1,-1,1⟩
    | 3,3,3,2 =>
      if back then block3 x y
        ⟨2,-2,2,0⟩ ⟨0,0,0,2⟩ ⟨0,0,-2,0⟩
        ⟨-2,2,0,-2⟩ ⟨-1,-1,1,-1⟩ ⟨1,-1,1,1⟩
        ⟨2,-2,2,0⟩ ⟨1,1,-1,1⟩ ⟨1,1,-1,1⟩
      else block3 x y
        ⟨2,0,-2,2⟩ ⟨-2,2,-2,0⟩ ⟨0,2,-2,2⟩
        ⟨2,0,0,0⟩ ⟨-1,1,-1,1⟩ ⟨1,-1,-1,1⟩
        ⟨0,0,0,-2⟩ ⟨1,-1,1,-1⟩ ⟨1,-1,1,-1⟩
    | 3,3,3,3 =>
      if back then block2 x y
        ⟨-1,1,1,-1⟩ ⟨0,0,0,2⟩
        ⟨0,1,0,-1⟩ ⟨1,-1,-1,1⟩
      else block2 x y
        ⟨-1,1,-1,-1⟩ ⟨-1,0,-1,0⟩
        ⟨2,0,0,0⟩ ⟨1,-1,1,1⟩
    | _,_,_,_ =>
      let t := scalar a b c d
      if back then ⟨t.a,-t.d,-t.c,-t.b⟩ else t
  else ⟨0,0,0,0⟩

/-- Associator and inverse associator of the parameter `z`. -/
noncomputable def symbol (z : ℂ) : Symbol :=
  fun a b c d x y => eval z (entry false a b c d x y) / 2

noncomputable def inverse (z : ℂ) : Symbol :=
  fun a b c d y x => eval z (entry true a b c d x y) / 2

theorem supported (z : ℂ) : FSymbol.Supported allows (symbol z) := by
  intro a b c d x y
  contrapose!
  intro h
  have h' : ¬(allows a b x ∧ allows x c d ∧ allows b c y ∧ allows a y d) :=
    fun ⟨w,p,q,r⟩ => h w p q r
  simp [symbol, entry, h', eval]

theorem normalized (z : ℂ) : FSymbol.Normalized allows 0 (symbol z) := by
  have u : ∀ a b c, allows a b c → entry false a 0 b c a b = ⟨2,0,0,0⟩ := by decide
  intro a b c h
  norm_num [symbol, u a b c h, eval]

end Symbols
end CatLib.RankFour.SPrime
