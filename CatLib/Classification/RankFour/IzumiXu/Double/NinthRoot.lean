/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:02:39 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.CubicPhase
public import CatLib.FusionCategory.FusionMultiplicity.IntegerCoordinates

/-! # Exact ninth-root arithmetic for the reduced equations -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Choice of the two cyclotomic generators, common to all equations. -/
structure Roots (z η : ℂ) : Prop where
  cubic : Cubic z
  root : η ^ 3 = z

namespace Ninth
open FusionMultiplicity.IntegerCoordinates

/-- Integral coordinates in the basis `1, z, η, zη, η², zη²`,
where `z = η³` and `z² + z + 1 = 0`. -/
abbrev Coeff := K × L

def const (a : ℤ) : Coeff := ((a,0),0)

def third (a : Group) : Coeff :=
  if a = 0 then const 1 else if a = 1 then ((0,1),0) else ((-1,-1),0)

def root : Coeff := (0,(1,0),0)
def inverse : Coeff := (0,0,(-1,-1))

def pair (a b : K) : K :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

def shift (a : K) : K := (-a.2,a.1 - a.2)

def raw (x y : Coeff) : Coeff :=
  (pair x.1 y.1 + shift (pair x.2.1 y.2.2 + pair x.2.2 y.2.1),
   pair x.1 y.2.1 + pair x.2.1 y.1 + shift (pair x.2.2 y.2.2),
   pair x.1 y.2.2 + pair x.2.1 y.2.1 + pair x.2.2 y.1)

def normal {α : Type} (x : Coeff) (f : Coeff → α) :=
  withR ((0,x.1),x.2) fun a => f (a.1.2,a.2)

theorem normal_apply {α : Type} (x : Coeff) (f : Coeff → α) : normal x f = f x := by
  rw [normal,withR_apply]

/-- A short product for the cases in the cubic subring. -/
def times (x y : Coeff) : Coeff :=
  normal x fun a => normal y fun b =>
    if a.2 = 0 ∧ b.2 = 0 then (pair a.1 b.1,0) else raw a b

scoped infixl:70 " ⊛ " => times

variable {z η : ℂ}
def ground (z : ℂ) (x : K) := (x.1 : ℂ) + x.2 * z

def value (z η : ℂ) (x : Coeff) :=
  ground z x.1 + ground z x.2.1 * η + ground z x.2.2 * η ^ 2

theorem ground_add (a b : K) : ground z (a+b) = ground z a + ground z b := by
  simp [ground]; ring

theorem ground_pair (c : Cubic z) (a b : K) :
    ground z (pair a b) = ground z a * ground z b := by
  simp [ground,pair]
  unfold Cubic at c
  linear_combination -(a.2 : ℂ) * (b.2 : ℂ) * c

theorem ground_shift (c : Cubic z) (a : K) : ground z (shift a) = ground z a * z := by
  simp [ground,shift]
  unfold Cubic at c
  linear_combination -(a.2 : ℂ) * c

theorem value_add (a b : Coeff) : value z η (a+b) = value z η a + value z η b := by
  simp [value,ground_add]; ring

@[simp] theorem value_zero : value z η 0 = 0 := by simp [value,ground]
@[simp] theorem value_const (a : ℤ) : value z η (const a) = a := by simp [value,ground,const]
@[simp] theorem value_root : value z η root = η := by simp [value,ground,root]

theorem value_raw (h : Roots z η) (a b : Coeff) :
    value z η (raw a b) = value z η a * value z η b := by
  simp only [value,raw,ground_add,ground_pair h.cubic,ground_shift h.cubic]
  linear_combination -(ground z a.2.1 * ground z b.2.2 + ground z a.2.2 * ground z b.2.1 +
    η * ground z a.2.2 * ground z b.2.2) * h.root

theorem value_times (h : Roots z η) (a b : Coeff) :
    value z η (a ⊛ b) = value z η a * value z η b := by
  rw [times,normal_apply,normal_apply]
  split
  · next e =>
      simp [value,ground_pair h.cubic,e.1,e.2,show ground z 0 = 0 by simp [ground]]
  exact value_raw h a b

theorem value_third (h : Roots z η) (i : Group) : value z η (third i) = phase z i := by
  have c := h.cubic
  unfold Cubic at c
  fin_cases i <;> norm_num [third,phase,value,ground,const,c,sub_eq_add_neg]

theorem value_inverse (h : Roots z η) : value z η inverse * η = 1 := by
  have c := h.cubic
  unfold Cubic at c
  have w : ground z (-1,-1) = z ^ 2 := by simp [ground,c]; ring
  rw [value,inverse]
  simp only [w,show ground z 0 = 0 by simp [ground],zero_mul,zero_add,mul_assoc,
    ← pow_succ,h.root,h.cubic.cube]

end Ninth

end CatLib.IzumiXu.Classification.Double
