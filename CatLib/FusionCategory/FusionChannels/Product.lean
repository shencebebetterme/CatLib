/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:26:16 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Associator

/-! # Products of multiplicity-free recoupling systems -/
@[expose] public section
namespace CatLib.FusionChannels
variable {I J k : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Field k]

/-- A pair of channels is admissible precisely when both component channels are. -/
def prod (N : FusionChannels I) (P : FusionChannels J) : FusionChannels (I × J) where
  unit := (N.unit,P.unit)
  allows a b c := N.allows a.1 b.1 c.1 && P.allows a.2 b.2 c.2
  unit_left a c := by simp [N.unit_left,P.unit_left,Prod.ext_iff]
  unit_right a c := by simp [N.unit_right,P.unit_right,Prod.ext_iff]

omit [DecidableEq I] [DecidableEq J] in
private theorem split_sum (f : I → k) (g : J → k) :
    (∑ z : I × J, f z.1*g z.2)=(∑ x,f x)*(∑ y,g y) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [DecidableEq I] [DecidableEq J] in
private theorem split_two (f g : I → k) (h l : J → k) :
    (∑ z : I × J,(f z.1*h z.2)*(g z.1*l z.2))=(∑ x,f x*g x)*(∑ y,h y*l y) := by
  rw [←split_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] [DecidableEq J] in
/-- The three-factor sum appearing in the pentagon and hexagons of a
product splits as the product of the corresponding component sums. -/
theorem split_three (f g h : I → k) (l m n : J → k) :
    (∑ z : I × J,(f z.1*l z.2)*(g z.1*m z.2)*(h z.1*n z.2))=
      (∑ x,f x*g x*h x)*(∑ y,l y*m y*n y) := by
  rw [←split_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Independent changes of fusion tree in each factor give the product
recoupling. The intermediate summation label is a pair. -/
def Recoupling.prod {N : FusionChannels I} {P : FusionChannels J}
    (A : N.Recoupling k) (B : P.Recoupling k) : (N.prod P).Recoupling k where
  F a b c d x y := A.F a.1 b.1 c.1 d.1 x.1 y.1 * B.F a.2 b.2 c.2 d.2 x.2 y.2
  supported a b c d x y nz := by
    have ha := A.supported _ _ _ _ _ _ (left_ne_zero_of_mul nz)
    have hb := B.supported _ _ _ _ _ _ (right_ne_zero_of_mul nz)
    simp_all [FusionChannels.prod,Bool.and_eq_true]
  rows a b c d x y := by
    rw [split_two,A.rows,B.rows]
    split_ifs <;> simp_all [FusionChannels.prod,Prod.ext_iff,Bool.and_eq_true] <;> grind
  columns a b c d x y := by
    rw [split_two (fun z => A.F _ _ _ _ z x.1) (fun z => A.F _ _ _ _ z y.1)
      (fun z => B.F _ _ _ _ z x.2) (fun z => B.F _ _ _ _ z y.2),A.columns,B.columns]
    split_ifs <;> simp_all [FusionChannels.prod,Prod.ext_iff,Bool.and_eq_true] <;> grind
  triangle a b d h := by
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
    change A.F _ N.unit _ _ _ _ * B.F _ P.unit _ _ _ _=1
    rw [A.triangle _ _ _ f,B.triangle _ _ _ g,one_mul]
  pentagon a b c d e x p z t := by
    rw [split_three (A.F _ _ _ _ _) (fun y => A.F _ y _ _ _ _) (fun y => A.F _ _ _ _ y _)
      (B.F _ _ _ _ _) (fun y => B.F _ y _ _ _ _) (fun y => B.F _ _ _ _ y _),A.pentagon,B.pentagon]
    ring

end CatLib.FusionChannels
