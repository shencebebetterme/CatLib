/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:04:27 +08:00
-/
module

public import CatLib.Modular.SelfCrossing

/-! # The half-twist and rotation on three strands

The full twist becomes trivial on trivalent operations with a common
twist-free input and output label. This gives a pair of operators of
orders dividing two and three.
-/

@[expose] public section
noncomputable section
namespace CatLib.ThreeStrands
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
variable (X : C)

abbrev triple := (X ⊗ X) ⊗ X
abbrev V := triple X ⟶ X

def first : triple X ≅ triple X := whiskerRightIso (β_ X X) X

def turn : triple X ≅ triple X := α_ X X X ≪≫ β_ X (X ⊗ X)

def half : triple X ≅ triple X := turn X ≪≫ first X

theorem other :
    (half X).hom = (first X).hom ≫ (β_ (X ⊗ X) X).hom ≫ (α_ X X X).inv := by
  simp only [half,turn,first,Iso.trans_hom,whiskerRightIso_hom,braiding_tensor_left_hom,
    braiding_tensor_right_hom,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id]

theorem turn_sq : (turn X).hom ≫ (turn X).hom = (first X).hom ≫ (half X).hom := by
  change ((α_ X X X).hom ≫ (β_ X (X ⊗ X)).hom) ≫ (α_ X X X).hom ≫ (β_ X (X ⊗ X)).hom =
    (β_ X X).hom ▷ X ≫ ((α_ X X X).hom ≫ (β_ X (X ⊗ X)).hom) ≫ (β_ X X).hom ▷ X
  simp only [Category.assoc]
  rw [← braiding_naturality_right,braiding_tensor_right_hom_assoc]
  simp only [Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc]

theorem turn_cube :
    (turn X).hom ≫ (turn X).hom ≫ (turn X).hom = (half X).hom ≫ (half X).hom := by
  rw [turn_sq,←Category.assoc]; rfl

theorem half_sq :
    (half X).hom ≫ (half X).hom =
    (doubleBraiding (X ⊗ X) X).hom ≫ (doubleBraiding X X).hom ▷ X := by
  conv_lhs => lhs; rw [other]
  simp only [first,half,turn,Iso.trans_hom,whiskerRightIso_hom,doubleBraiding,
    Category.assoc,Iso.inv_hom_id_assoc,comp_whiskerRight]
  rw [braiding_naturality_left_assoc,braiding_naturality_right_assoc]

variable [RigidCategory C]

theorem full (r : RibbonStructure C) (t : r.θ.hom.app X = 𝟙 X) (v : V X) :
    (half X).hom ≫ (half X).hom ≫ v = v := by
  have n : v ≫ r.θ.hom.app X = r.θ.hom.app ((X ⊗ X) ⊗ X) ≫ v :=
    r.θ.hom.naturality v
  rw [t,r.tensor,r.tensor,t,Category.comp_id] at n
  rw [←Category.assoc,half_sq]
  simpa only [tensorHom_def,whiskerLeft_id,id_whiskerRight,Category.comp_id,
    Category.id_comp,Category.assoc] using n.symm

variable [Preadditive C] [Linear ℂ C]

def act (f : triple X ≅ triple X) : V X ≃ₗ[ℂ] V X :=
  Linear.homCongr ℂ f.symm (Iso.refl X)

omit [RigidCategory C] [BraidedCategory C] in
theorem act_apply (f : triple X ≅ triple X) (v : V X) :
    act X f v = f.hom ≫ v := by
  rw [act,Linear.homCongr_apply,Iso.symm_inv,Iso.refl_hom,Category.comp_id]

theorem involution (r : RibbonStructure C) (t : r.θ.hom.app X = 𝟙 X) :
    (act X (half X)).toLinearMap^2 = 1 := by
  apply LinearMap.ext
  intro v
  change act X _ (act X _ v) = v
  rw [act_apply,act_apply,full X r t]

theorem third (r : RibbonStructure C) (t : r.θ.hom.app X = 𝟙 X) :
    ((act X (half X)).toLinearMap * (act X (first X)).toLinearMap)^3 = 1 := by
  let a := (act X (first X)).toLinearMap
  let d := (act X (half X)).toLinearMap
  let b := (act X (turn X)).toLinearMap
  have h : d*d = 1 := involution X r t
  have c : b*b*b = 1 := by
    apply LinearMap.ext
    intro v
    change act X (turn X) (act X (turn X) (act X (turn X) v)) = v
    rw [act_apply,act_apply,act_apply,← Category.assoc,← Category.assoc,
      Category.assoc (turn X).hom,turn_cube,Category.assoc,full X r t]
  have e : b*a = d := by
    apply LinearMap.ext
    intro v
    change act X (turn X) (act X (first X) v) = act X (half X) v
    rw [act_apply,act_apply,act_apply,←Category.assoc]
    rfl
  have u : a*d = b*b := by
    calc
      a*d = (b*b)*b*(a*d) := by rw [c,one_mul]
      _ = b*b := by rw [mul_assoc,←mul_assoc b a d,e,h,mul_one]
  change (d*a)^3 = 1
  have k : (a*d)^3 = 1 := by
    rw [u,←pow_two,←pow_mul,show 2*3=3*2 from rfl,pow_mul,
      show b^3 = 1 by rw [pow_succ,pow_two,c],one_pow]
  calc
    (d*a)^3 = d*(a*d)^3*d := by simp only [pow_succ,pow_zero,one_mul,mul_assoc,h,mul_one]
    _ = 1 := by rw [k,mul_one,h]

end CatLib.ThreeStrands
