/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:42:42 +08:00
-/
module

public import CatLib.Models.IzumiXu.Coefficients

/-! # Recoupling coefficients for the near-group category of type ℤ/3 + 3

The matrices are obtained from Evans–Gannon, *Near-group fusion categories
and their doubles*, arXiv:1208.1500, (2.4)–(2.6), Corollary 5 and Table 2.
The three copies of X in X² are indexed by characters in additive notation.
The proofs below this file check the equations independently of reconstruction
from Cuntz isometries.
-/

@[expose] public section
namespace CatLib.IzumiXu
open Coeff

def multiplicity (a b d : Label) : ℕ :=
  if a.val < 3 then
    if b.val < 3 then if d.val = (a.val+b.val)%3 then 1 else 0
    else if d.val = 3 then 1 else 0
  else if b.val < 3 then if d.val = 3 then 1 else 0
  else if d.val = 3 then 3 else 1

def rot (n : ℕ) (x : R) : R :=
  match n%3 with
  | 0 => x
  | 1 => phase x
  | _ => phase (phase x)

/-- Numerators of the conjugates of b(0), b(1), b(2). -/
def bStar (n : ℕ) : R :=
  let z : K := (3,1)
  match n%3 with
  | 0 => (((0,-6),0),0)
  | 1 => conj (phase (((0,3),z),(0,z+z)))
  | _ => conj (phase (((0,3),-z),(0,-(z+z))))

def numerator (a b c d x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  if a.val < 3 then
    if b.val < 3 then scale
    else if c.val < 3 then rot (a.val*c.val) scale
    else if d.val < 3 then scale
    else if j = k then rot (2*a.val*k) scale else 0
  else if b.val < 3 then
    if c.val < 3 then scale
    else if d.val < 3 then rot (b.val*d.val) scale
    else if j = (l+b.val)%3 then scale else 0
  else if c.val < 3 then
    if d.val < 3 then scale
    else if i = (l+c.val)%3 then rot (c.val*(2*c.val+l)) scale else 0
  else if d.val < 3 then rot (k*k+2*i*(d.val+k)) (((6,0),0),((-6,0),0))
  else if x.val < 3 then
    if y.val < 3 then rot (2*x.val*y.val) (((0,6),0),0)
    else rot (l*(x.val+2*k)) ((0,(4,0)),(0,(2,0)))
  else if y.val < 3 then
    if (i+j+y.val)%3 = 0 then rot (2*(i+y.val)^2) ((0,(6,0)),0) else 0
  else if l = (i+j)%3 then rot (2*(j*j+k*l)) (bStar (k+2*j)) else 0

def inverseNumerator (a b c d x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  conj (numerator a b c d x i j y k l)

noncomputable def F (a b c d x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : ℂ :=
  value (numerator a b c d x i j y k l) / 18

noncomputable def G (a b c d x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : ℂ :=
  value (inverseNumerator a b c d x i j y k l) / 18

end CatLib.IzumiXu
