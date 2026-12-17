/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:45:11 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Edge

/-! # Recoupling on single paths

A scalar comparison of the two inclusions gives both scalar entries
of the path interchange, since all the edge splittings are normalized.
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

/-- Inclusion obtained by first taking the right edge. -/
def viaR (r : Edge (m ⊗ Y) p) (s : Edge (X ⊗ p) q) : q ⟶ (X ⊗ m) ⊗ Y :=
  s.i ≫ X ◁ r.i ≫ (α_ X m Y).inv

/-- Inclusion obtained by first taking the left edge. -/
def viaL (l : Edge (X ⊗ m) n) (t : Edge (n ⊗ Y) q) : q ⟶ (X ⊗ m) ⊗ Y :=
  t.i ≫ l.i ▷ Y

/-- The interchange of inclusions acts by one scalar. -/
def Slide (l : Edge (X ⊗ m) n) (r : Edge (m ⊗ Y) p)
    (s : Edge (X ⊗ p) q) (t : Edge (n ⊗ Y) q) (k : ℂˣ) : Prop :=
  viaR r s = (k : ℂ) • viaL l t

theorem viaR_split (r : Edge (m ⊗ Y) p) (s : Edge (X ⊗ p) q) :
    viaR r s ≫ (α_ X m Y).hom ≫ X ◁ r.p ≫ s.p = 𝟙 q := by
  simp only [viaR,Category.assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,
    r.split,whiskerLeft_id,Category.id_comp,s.split]

theorem viaL_split (l : Edge (X ⊗ m) n) (t : Edge (n ⊗ Y) q) :
    viaL l t ≫ l.p ▷ Y ≫ t.p = 𝟙 q := by
  simp only [viaL,Category.assoc,← comp_whiskerRight_assoc,l.split,id_whiskerRight,
    Category.id_comp,t.split]

namespace Slide
variable {l : Edge (X ⊗ m) n} {r : Edge (m ⊗ Y) p}
  {s : Edge (X ⊗ p) q} {t : Edge (n ⊗ Y) q} {k : ℂˣ}

theorem rev (h : Slide l r s t k) :
    viaL l t = (↑(k⁻¹) : ℂ) • viaR r s := by
  rw [show viaR r s = _ from h,smul_smul,Units.inv_mul,one_smul]

theorem entry (h : Slide l r s t k) : Entry l r s t k (↑(k⁻¹)) := by
  constructor
  · rw [← Category.assoc _ (α_ X m Y).inv,← Category.assoc]
    change viaR r s ≫ _ = _
    rw [show viaR r s = _ from h,Linear.smul_comp,viaL_split]
  · rw [← Category.assoc]
    change viaL l t ≫ _ = _
    rw [h.rev,Linear.smul_comp,viaR_split]

theorem one (h : Slide l r s t 1) : Entry l r s t 1 1 := by simpa using h.entry


theorem opposite :
    Slide l r s t k ↔
      t.i ≫ l.i ▷ Y ≫ (α_ X m Y).hom = (↑(k⁻¹) : ℂ) • (s.i ≫ X ◁ r.i) := by
  constructor
  · intro h
    have e := h.rev =≫ (α_ X m Y).hom
    simpa only [viaL,viaR,Category.assoc,Linear.smul_comp,Iso.inv_hom_id,Category.comp_id] using e
  · intro h
    have e := h =≫ (α_ X m Y).inv
    simp only [Category.assoc,Linear.smul_comp,Iso.hom_inv_id,Category.comp_id] at e
    unfold Slide viaR viaL
    rw [e,smul_smul,Units.mul_inv,one_smul]

end Slide

end CatLib.Fibonacci
