/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:18:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrontContraction
public import CatLib.FusionCategory.Frobenius.MiddleBar

/-! # Lifting cycles inside the selected bar

Apply the front contraction in the ambient complex and then project
to the selected image. No bimodule linearity of the contraction is
required, since we lift cycles of the underlying objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Abelian C] [MonoidalPreadditive C] [PreservesFiniteColimits (tensorLeft B)]
    [PreservesFiniteColimits (tensorRight B)]
    (q : B ⟶ B) (hq : q ≫ q = q)
    (hc : (q ⊗ₘ q) ≫ μ[B] ≫ q = (q ⊗ₘ q) ≫ μ[B])
attribute [local instance] bimodAbelian
local notation "P" => Bimod.regular (Mon.mk B)
local notation "G" => middleBar B q hq hc
local notation "j" => middleInclusion B q hq hc
local notation "e" => middleProjector B P q
local notation "W" => word B P

def retractMiddle (n : ℕ) : W (n+1) ⟶ (G).X n := factorThruImage (e n)
local notation "r" => retractMiddle B q hq hc

theorem retractMiddle_comp (n : ℕ) :
    (r n).hom ≫ ((j).f n).hom = (e n).hom :=
  congrArg Bimod.Hom.hom (image.fac (e n))

theorem middle_comp_retract (n : ℕ) :
    ((j).f n).hom ≫ (r n).hom = 𝟙 _ := by
  have h : (j).f n ≫ r n = 𝟙 _ := by
    apply (cancel_mono (image.ι (e n))).mp
    rw [Category.assoc, Category.id_comp]
    change (j).f n ≫ factorThruImage (e n) ≫ image.ι (e n) = (j).f n
    rw [image.fac, middleInclusion_fixed]
  exact congrArg Bimod.Hom.hom h

theorem middle_comm (n : ℕ) :
    ((G).d (n+1) n).hom ≫ ((j).f n).hom = ((j).f (n+1)).hom ≫ (d B P (n+1)).hom := by
  have h := ((j).comm (n+1) n).symm
  rw [complex_d] at h
  exact congrArg Bimod.Hom.hom h

theorem lift_middle_cycle (a : 𝟙_ C ⟶ B) (v : B ⟶ B ⊗ B)
    (hv : v ≫ B ◁ q = v) (hm : v ≫ μ[B] = Invariant.left B P a)
    (hr : B ◁ q ≫ μ[B] ≫ v = B ◁ q ≫ v ▷ B ≫ right B B)
    (n : ℕ) {V : C} (x : V ⟶ ((G).X (n+1)).X)
    (hx : x ≫ ((G).d (n+1) n).hom = 0) :
    ∃ y : V ⟶ ((G).X (n+2)).X,
      y ≫ ((G).d (n+2) (n+1)).hom = x ≫ Invariant.left B ((G).X (n+1)) a := by
  let z := x ≫ ((j).f (n+1)).hom
  have hz : z ≫ (e (n+1)).hom = z := by
    dsimp only [z]
    rw [Category.assoc,
      show ((j).f (n+1)).hom ≫ (e (n+1)).hom = ((j).f (n+1)).hom from
        congrArg Bimod.Hom.hom (middleInclusion_fixed B q hq hc (n+1))]
  have hd : z ≫ (d B P (n+1)).hom = 0 := by
    dsimp only [z]
    rw [Category.assoc, ← middle_comm, ← Category.assoc, hx, zero_comp]
  have closed : z ≫ front B P v (n+2) ≫ (e (n+2)).hom = z ≫ front B P v (n+2) := by
    have h := congrArg (fun f => z ≫ f) (front_closed B P q v hq hv (n+1))
    simp only [← Category.assoc, hz] at h
    rw [← Category.assoc]
    exact h
  have lift : (z ≫ front B P v (n+2)) ≫ (d B P (n+2)).hom =
      z ≫ Invariant.left B (W (n+2)) a := by
    have h := congrArg (fun f => z ≫ f) (front_contraction B P q v a hm hr n)
    simp only [← Category.assoc, hz, frontSum, Preadditive.comp_add, hd, zero_comp, add_zero] at h
    exact h
  refine ⟨(z ≫ front B P v (n+2)) ≫ (r (n+2)).hom, ?_⟩
  suffices h : ((z ≫ front B P v (n+2)) ≫ (r (n+2)).hom) ≫
      ((G).d (n+2) (n+1)).hom ≫ ((j).f (n+1)).hom =
      x ≫ Invariant.left B ((G).X (n+1)) a ≫ ((j).f (n+1)).hom by
    have t := congrArg (fun f => f ≫ (r (n+1)).hom) h
    simpa only [Category.assoc, middle_comp_retract, Category.comp_id] using t
  rw [middle_comm, Category.assoc, ← Category.assoc (r (n+2)).hom, retractMiddle_comp,
    ← Category.assoc, Category.assoc z, closed, lift, Invariant.left_natural, ← Category.assoc]
  rfl

end CatLib.Frobenius.Hochschild.Bar
