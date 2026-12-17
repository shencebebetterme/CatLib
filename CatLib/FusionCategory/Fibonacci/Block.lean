/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:51:46 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.String

/-! # Digon interchanges from the two one-color recoupling laws

The loop relation for each action is tested on the other action.
The two resulting identities fix the mixed two-dimensional block.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

variable {X Y m n p q : C}

namespace Digon

variable {l : Left X m n} {r : Right Y m n} {k j : ℂˣ}

def pushL (X : C) (f : p ⟶ m ⊗ Y) : X ⊗ p ⟶ (X ⊗ m) ⊗ Y :=
  X ◁ f ≫ (α_ X m Y).inv

def pushR (Y : C) (f : n ⟶ X ⊗ m) : n ⊗ Y ⟶ X ⊗ (m ⊗ Y) :=
  f ▷ Y ≫ (α_ X m Y).hom

local notation "atL" => (X ◁ l.e.hom) ▷ Y
local notation "wL" => pushL X (pushL X r.e.hom)
local notation "wR" => pushR Y (pushR Y l.e.hom)

theorem colL {s : Edge (X ⊗ n) q} {t : Edge (n ⊗ Y) q}
    (h : Slide l.up r.up s t k) (z : Edge (X ⊗ q) p) :
    viaR t z ≫ atL = (↑(k⁻¹) : ℂ) • ((z.i ≫ X ◁ s.i) ≫ wL) := by
  have e : t.i ≫ l.e.hom ▷ Y = (↑(k⁻¹) : ℂ) • (s.i ≫ pushL X r.e.hom) := h.rev
  rw [viaR,Category.assoc,Category.assoc,← associator_inv_naturality_middle,
    ← whiskerLeft_comp_assoc,e,MonoidalLinear.whiskerLeft_smul,whiskerLeft_comp,
    Linear.smul_comp,Linear.comp_smul,Category.assoc]
  simp only [pushL,Category.assoc]

theorem rowL {s : Edge (X ⊗ n) q} {t : Edge (n ⊗ Y) q}
    (h : Slide l.up r.up s t k) :
    viaL l.loop t ≫ atL =
      (↑(k⁻¹) : ℂ) • ((s.i ≫ l.localData.trL n) ≫ wL) := by
  have e : t.i ≫ l.e.hom ▷ Y = (↑(k⁻¹) : ℂ) • (s.i ≫ pushL X r.e.hom) := h.rev
  have eq : l.localData.trL n ≫ wL =
      pushL X r.e.hom ≫ l.localData.trL m ▷ Y := by
    simpa only [Local.trL,pushL,Category.assoc] using Slide.descend_tr l.localData.tr r.e.hom
  rw [viaL,Category.assoc,← comp_whiskerRight,l.loop_hom,comp_whiskerRight,
    ← Category.assoc,e,Linear.smul_comp,Category.assoc,Category.assoc,eq]

theorem rootL :
    viaL l.down r.up ≫ atL = l.localData.cupL n ≫ wL := by
  rw [viaL,Category.assoc,← comp_whiskerRight,l.down_hom]
  simpa only [Right.up,Local.cupL,pushL,Category.assoc] using
    (Slide.descend_cup l.localData.cup r.e.hom).symm

theorem stayL (h : Slide l.up r.up l.loop r.loop k) :
    viaR r.loop l.loop = (↑(k⁻¹) : ℂ) • viaL l.down r.up +
      (-alpha) • viaL l.loop r.loop := by
  apply (cancel_mono atL).mp
  rw [colL h,l.stay,Preadditive.add_comp,Linear.smul_comp,smul_add,
    Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,rootL,rowL h,smul_comm _ (-alpha)]

theorem moveL (h : Slide l.up r.up l.loop r.loop k) (g : Slide l.up r.up l.down r.down j) :
    viaR r.down l.up = (alpha * (↑(j⁻¹) : ℂ)) • viaL l.down r.up +
      (alpha * (↑(j⁻¹) : ℂ) * (k : ℂ)) • viaL l.loop r.loop := by
  apply (cancel_mono atL).mp
  rw [colL g,show l.up.i = l.e.hom from rfl,l.move,Preadditive.add_comp,Linear.smul_comp,
    Linear.smul_comp,smul_add,Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,rootL,rowL h,
    smul_smul,smul_smul,smul_smul,mul_assoc _ (k : ℂ),Units.mul_inv,mul_one,mul_comm _ alpha]

theorem unitL (h : Slide l.up r.up l.loop r.loop k) (g : Slide l.up r.up l.down r.down (k^2)) :
    Slide l.loop r.loop l.down r.down k := by
  unfold Slide
  apply (cancel_mono atL).mp
  rw [colL h,l.unit,Linear.smul_comp,rowL g,smul_smul,← inv_pow,sq,Units.val_mul,← mul_assoc,Units.mul_inv,one_mul]


theorem colR (h : Slide l.up r.up l.loop r.loop k) :
    viaL l.loop r.loop ≫ ((α_ X n Y).hom ≫ X ◁ (r.e.hom ▷ Y)) =
      (k : ℂ) • ((r.loop.i ≫ r.loop.i ▷ Y) ≫ wR) := by
  have e : l.loop.i ≫ X ◁ r.e.hom = (k : ℂ) • (r.loop.i ≫ pushR Y l.e.hom) := by
    simpa only [viaR,viaL,Left.up,Right.up,Category.assoc,Linear.smul_comp,
      Iso.inv_hom_id,Category.comp_id,pushR] using (show viaR r.up l.loop = _ from h) =≫ (α_ X m Y).hom
  rw [viaL,Category.assoc,← associator_naturality_middle,← comp_whiskerRight_assoc,
    e,MonoidalLinear.smul_whiskerRight,comp_whiskerRight,Linear.smul_comp,Linear.comp_smul,
    Category.assoc]
  simp only [pushR,Category.assoc]

theorem rowR (h : Slide l.up r.up l.loop r.loop k) :
    viaR r.loop l.loop ≫ ((α_ X n Y).hom ≫ X ◁ (r.e.hom ▷ Y)) =
      (k : ℂ) • ((r.loop.i ≫ r.localData.trR n) ≫ wR) := by
  have e : l.loop.i ≫ X ◁ r.e.hom = (k : ℂ) • (r.loop.i ≫ pushR Y l.e.hom) := by
    simpa only [viaR,viaL,Left.up,Right.up,Category.assoc,Linear.smul_comp,
      Iso.inv_hom_id,Category.comp_id,pushR] using (show viaR r.up l.loop = _ from h) =≫ (α_ X m Y).hom
  have eq : r.localData.trR n ≫ wR =
      pushR Y l.e.hom ≫ X ◁ r.localData.trR m := by
    simpa only [Local.trR,pushR,Category.assoc] using Slide.descendR_tr r.localData.tr l.e.hom
  rw [viaR,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp,
    r.loop_hom,whiskerLeft_comp,← Category.assoc,e,Linear.smul_comp,Category.assoc,Category.assoc,eq]

theorem rootR :
    viaR r.down l.up ≫ ((α_ X n Y).hom ≫ X ◁ (r.e.hom ▷ Y)) = r.localData.cupR n ≫ wR := by
  rw [viaR,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp,r.down_hom]
  simpa only [Left.up,Local.cupR,pushR,Category.assoc] using
    (Slide.descendR_cup r.localData.cup l.e.hom).symm

theorem stayR (h : Slide l.up r.up l.loop r.loop k) :
    viaL l.loop r.loop = (k : ℂ) • viaR r.down l.up + (-alpha) • viaR r.loop l.loop := by
  apply (cancel_mono ((α_ X n Y).hom ≫ X ◁ (r.e.hom ▷ Y))).mp
  rw [colR h,r.stay,Preadditive.add_comp,Linear.smul_comp,smul_add,
    Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,rootR,rowR h,smul_comm _ (-alpha)]

end Digon
end CatLib.Fibonacci
