/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:42:42 +08:00
-/
module

public import CatLib.Models.IzumiXu.Coefficients
public import CatLib.FusionCategory.FusionMultiplicity.IntegerSymbols

/-! # Recoupling coefficients for C₃ near-group categories of multiplicities 3 and 6

The multiplicity-three matrices are obtained from Evans–Gannon, *Near-group fusion categories
and their doubles*, arXiv:1208.1500, (2.4)–(2.6), Corollary 5 and Table 2.
The three copies of X in X² are indexed by characters in additive notation.
The proofs below this file check the equations independently of reconstruction
from Cuntz isometries.

For multiplicity six we use Izumi, *A Cuntz algebra approach to the
classification of near-group categories*, arXiv:1512.04288, §10.6,
Theorem 10.19. We take the representative x = 0 with y positive.
This basis makes inversion on C₃ act by a permutation of the slots.
Each slot records a character modulo three and a choice of copy.
The 4 by 4 matrix has rows (i,l) and columns (j,k) in the copy labels.
-/

@[expose] public section
namespace CatLib.IzumiXu
open Coeff

def rule (s : Branch) (a b d : Label) : ℕ :=
  if a.val < 3 then
    if b.val < 3 then if d.val = (a.val+b.val)%3 then 1 else 0
    else if d.val = 3 then 1 else 0
  else if b.val < 3 then if d.val = 3 then 1 else 0
  else if d.val = 3 then s.mult else 1

abbrev multiplicity := rule .three

def rot (n : ℕ) (x : R) : R :=
  match n%3 with
  | 0 => x
  | 1 => phase x
  | _ => phase (phase x)

/-- Conjugate of the scalar b at a character, scaled by 72. -/
def scalarEntry (n : ℕ) : R :=
  let z : K := (12,4)
  match n%3 with
  | 0 => (((0,-24),0),0)
  | 1 => conj (phase (((0,12),z),(0,z+z)))
  | _ => conj (phase (((0,12),-z),(0,-(z+z))))

/-- Conjugate matrix coefficient for two copies of each character.
The three summands are the f₀, f₁ and f₀′ terms in Izumi's solution. -/
def matrixEntry (n i j k l : ℕ) : R :=
  let p : K := if n%3 = 0 then (-6,-6) else (3,3)
  let w : K := match n%3 with | 0 => 0 | 1 => (9,1) | _ => (-9,-1)
  let v : R := ((0,w),(0,w+w))
  let q : R := (((24,0),0),0)
  let B : R :=
    if (i+j+k+l)%2 ≠ 0 then
      if (if i = j then i else l) = 0 then -v else v
    else if i = j ∧ i = k then ((p+p+p,0),0)
    else ((p,0),0) + rot (if i = l then 0 else if i = j then 2 else 1) q
  conj (if n%3 = 0 then B else phase B)

def translate (i g : ℕ) : ℕ := (i+g)%3 + 3*(i/3)

variable (s : Branch)

def numerator (a b c d x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  if a.val < 3 then
    if b.val < 3 then scale
    else if c.val < 3 then rot (a.val*c.val) scale
    else if d.val < 3 then scale
    else if j = k then rot (2*a.val*k) scale else 0
  else if b.val < 3 then
    if c.val < 3 then scale
    else if d.val < 3 then rot (b.val*d.val) scale
    else if j = translate l b.val then scale else 0
  else if c.val < 3 then
    if d.val < 3 then scale
    else if i = translate l c.val then rot (c.val*(2*c.val+l)) scale else 0
  else if d.val < 3 then
    if i/3 = k/3 then rot (k*k+2*i*(d.val+k)) (((24,0),0),((-24,0),0)) else 0
  else if x.val < 3 then
    if y.val < 3 then rot (2*x.val*y.val) (((0,24),0),0)
    else if k/3 = l/3 then rot (l*(x.val+2*k)) ((0,(16,0)),(0,(8,0))) else 0
  else if y.val < 3 then
    if (i+j+y.val)%3 = 0 ∧ i/3 = j/3 then rot (2*(i+y.val)^2) ((0,(24,0)),0) else 0
  else if l%3 = (i+j)%3 then
    let n := k+2*j
    rot (2*(j*j+k*l)) (match s with
      | .three => scalarEntry n
      | .six => matrixEntry n (i/3) (j/3) (k/3) (l/3))
  else 0

def inverseNumerator (a b c d x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  conj (numerator s a b c d x i j y k l)

def symbols : FusionMultiplicity.IntegerSymbols 4 R :=
  ⟨rule s,scale,times s,numerator s,inverseNumerator s⟩

theorem evaluation : (symbols s).Evaluation (value s) 72 :=
  ⟨value_zero s,value_add s,value_times s,value_scale s,by norm_num⟩

noncomputable abbrev F := (symbols s).F (value s) 72
noncomputable abbrev G := (symbols s).G (value s) 72

end CatLib.IzumiXu
