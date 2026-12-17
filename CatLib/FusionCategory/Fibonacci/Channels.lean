/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:53:48 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Block

/-! # Initial coefficients on a Fibonacci digon

Projection to either of the two distinct simple endpoints determines a
nonzero scalar on each initial path. The two scalar parameters are linked
by the loop recoupling identity.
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

def outL (l : Edge (X ⊗ m) n) (t : Edge (n ⊗ Y) q) : (X ⊗ m) ⊗ Y ⟶ q :=
  l.p ▷ Y ≫ t.p

def outR (r : Edge (m ⊗ Y) p) (s : Edge (X ⊗ p) q) : (X ⊗ m) ⊗ Y ⟶ q :=
  (α_ X m Y).hom ≫ X ◁ r.p ≫ s.p

theorem LL (l : Edge (X ⊗ m) n) (t : Edge (n ⊗ Y) q) :
    viaL l t ≫ outL l t = 𝟙 q := viaL_split l t

theorem RR (r : Edge (m ⊗ Y) p) (s : Edge (X ⊗ p) q) :
    viaR r s ≫ outR r s = 𝟙 q := viaR_split r s

variable (l : Left X m n) (r : Right Y m n)

theorem complete :
    outL l.up r.down ≫ viaL l.up r.down + outL l.up r.loop ≫ viaL l.up r.loop =
      𝟙 ((X ⊗ m) ⊗ Y) := by
  have sum : r.down.p ≫ r.down.i + r.loop.p ≫ r.loop.i = 𝟙 (n ⊗ Y) := by
    simp only [Right.down,Right.loop,Category.assoc,Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc,← Preadditive.comp_add,← Preadditive.add_comp,
      ← MonoidalPreadditive.whiskerLeft_add,r.localData.total,whiskerLeft_id,
      Category.id_comp,Iso.hom_inv_id_assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight]
  unfold outL viaL
  simp only [Category.assoc,← Preadditive.comp_add]
  rw [← Category.assoc r.down.p,← Category.assoc r.loop.p,← Preadditive.add_comp,sum,Category.id_comp]
  simp only [Left.up,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight]

theorem opposite_zero [Simple m] [Simple n] (apart : ∀ f : m ⟶ n, f = 0) (g : n ⟶ m) :
    g = 0 := by
  by_contra ne
  let := isIso_of_hom_simple ne
  have e := IsIso.hom_inv_id g
  rw [apart (inv g),Limits.comp_zero] at e
  exact id_nonzero n e.symm

theorem slide_of_scalar [Simple q] (s : Edge (X ⊗ n) q) (t : Edge (n ⊗ Y) q)
    (eq : viaR r.up s ≫ outL l.up t ≫ viaL l.up t = viaR r.up s) :
    ∃ k, Slide l.up r.up s t k := by
  obtain ⟨a,h⟩ := endomorphism_simple_eq_smul_id ℂ (viaR r.up s ≫ outL l.up t)
  rw [← Category.assoc,← h,Linear.smul_comp,Category.id_comp] at eq
  have ne : a ≠ 0 := by
    intro z
    have e := RR r.up s
    rw [← eq,z,zero_smul,Limits.zero_comp] at e
    exact id_nonzero q e.symm
  exact ⟨Units.mk0 a ne,eq.symm⟩

theorem starts [Simple m] [Simple n] (apart : ∀ f : m ⟶ n, f = 0) :
    (∃ j, Slide l.up r.up l.down r.down j) ∧ (∃ k, Slide l.up r.up l.loop r.loop k) := by
  constructor
  · apply slide_of_scalar
    have e := viaR r.up l.down ≫= complete l r
    rw [Preadditive.comp_add,← Category.assoc _ (outL _ r.loop),apart (viaR r.up l.down ≫ outL l.up r.loop),Limits.zero_comp,add_zero,
      Category.comp_id] at e
    exact e
  · apply slide_of_scalar
    have e := viaR r.up l.loop ≫= complete l r
    rw [Preadditive.comp_add,← Category.assoc _ (outL _ r.down),opposite_zero apart (viaR r.up l.loop ≫ outL l.up r.down),Limits.zero_comp,
      zero_add,Category.comp_id] at e
    exact e

theorem LL10 [Simple m] [Simple n] (apart : ∀ f : m ⟶ n, f = 0) :
    viaL l.loop r.loop ≫ outL l.down r.up = 0 := by
  rw [viaL,outL,Category.assoc,← comp_whiskerRight_assoc,opposite_zero apart (l.loop.i ≫ l.down.p)]
  simp

theorem LL01 (apart : ∀ f : m ⟶ n, f = 0) :
    viaL l.down r.up ≫ outL l.loop r.loop = 0 := by
  rw [viaL,outL,Category.assoc,← comp_whiskerRight_assoc,apart (l.down.i ≫ l.loop.p)]
  simp

theorem RR10 [Simple m] [Simple n] (apart : ∀ f : m ⟶ n, f = 0) :
    viaR r.loop l.loop ≫ outR r.down l.up = 0 := by
  rw [viaR,outR,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc,opposite_zero apart (r.loop.i ≫ r.down.p)]
  simp

theorem RR01 (apart : ∀ f : m ⟶ n, f = 0) :
    viaR r.down l.up ≫ outR r.loop l.loop = 0 := by
  rw [viaR,outR,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc,apart (r.down.i ≫ r.loop.p)]
  simp


variable {l r} {j k : ℂˣ}

theorem scalar [Simple m] [Simple n] (apart : ∀ f : m ⟶ n, f = 0)
    (h : Slide l.up r.up l.loop r.loop k)
    (g : Slide l.up r.up l.down r.down j) : j = k^2 := by
  have e := stayR h =≫ outL l.down r.up
  rw [moveL h g,stayL h] at e
  simp only [Preadditive.add_comp,Linear.smul_comp,LL,LL10 l r apart,
    smul_zero,add_zero,smul_smul,← add_smul] at e
  have eq := (smul_eq_zero.mp e.symm).resolve_right (id_nonzero n)
  have nz : alpha ≠ 0 := by
    intro z
    have eq := alpha_id
    simp [z] at eq
  apply Units.ext
  rw [sq,Units.val_mul]
  apply mul_left_cancel₀ nz
  simp only [Units.val_inv_eq_inv_val] at eq
  field_simp at eq
  linear_combination -eq

end Digon
end CatLib.Fibonacci
