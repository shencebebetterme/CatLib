/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:47:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutRefine
public import CatLib.FusionCategory.Frobenius.DefectTransport

/-! # Moving the unfiltered word across the current right factors

All naturality is in the second argument of the half-braiding.
Neither the quotient nor the inclusion of the pullback needs to
come from a morphism in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section Move
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {Z A B D A' B' D' : C} (e : HalfBraiding Z)

def slide (A B D : C) : ((A ⊗ B) ⊗ D) ⊗ Z ≅ A ⊗ (Z ⊗ (B ⊗ D)) :=
  whiskerRightIso (α_ A B D) Z ≪≫ (α_ A (B ⊗ D) Z) ≪≫ whiskerLeftIso A (e.β (B ⊗ D)).symm

theorem slide_nat (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    (((f ⊗ₘ g) ⊗ₘ h) ▷ Z) ≫ (slide e A' B' D').hom =
      (slide e A B D).hom ≫ (f ⊗ₘ (Z ◁ (g ⊗ₘ h))) := by
  have he : ((g ⊗ₘ h) ▷ Z) ≫ (e.β (B' ⊗ D')).inv =
      (e.β (B ⊗ D)).inv ≫ Z ◁ (g ⊗ₘ h) := by
    rw [← cancel_mono (e.β (B' ⊗ D')).hom, Category.assoc, Category.assoc,
      e.naturality, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [slide, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← comp_whiskerRight, associator_naturality, comp_whiskerRight,
    Category.assoc, ← Category.assoc ((f ⊗ₘ (g ⊗ₘ h)) ▷ Z),
    ← tensorHom_id (f ⊗ₘ (g ⊗ₘ h)), associator_naturality,
    Category.assoc, tensorHom_comp_whiskerLeft, tensorHom_id, he,
    ← whiskerLeft_comp_tensorHom]
  simp only [Category.assoc]

variable [RightRigidCategory C] {Word : C → Prop} {s : WordMoves Word}

theorem slide_good (hz : Word Z)
    (he : ∀ {M}, Word M → s.good (e.β M).hom ∧ s.good (e.β M).inv)
    (ha : Word A) (hb : Word B) (hd : Word D) :
    s.good (slide e A B D).hom ∧ s.good (slide e A B D).inv := by
  simp only [slide, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv, Iso.symm_hom,
    ← tensorHom_id, ← id_tensorHom]
  have ht := s.tensor hb hd
  exact ⟨s.comp (s.prod (s.assoc ha hb hd).1 (s.id hz))
    (s.comp (s.assoc ha ht hz).1 (s.prod (s.id ha) (he ht).2)),
    s.comp (s.comp (s.prod (s.id ha) (he ht).1) (s.assoc ha ht hz).2)
      (s.prod (s.assoc ha hb hd).2 (s.id hz))⟩

end Move

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w} {F : C ⥤ C}
    (a : t.Context F) {Z A B D : C}

def tail (hz : Word Z) : t.Context (tensorRight Z ⋙ F) :=
  a.precompose (tensorRight Z) (fun h => s.tensor h hz) (by
    intro X Y hx hy f
    change t.norm.size (f ▷ Z) ≤ _
    rw [← tensorHom_id, t.norm.tensor_eq hx hy hz hz]
    exact mul_le_of_le_one_right bot_le (t.norm_good (s.id hz)))

theorem slide_isometry (e : HalfBraiding Z) (hz : Word Z)
    (he : ∀ {M}, Word M → s.good (e.β M).hom ∧ s.good (e.β M).inv)
    (ha : Word A) (hb : Word B) (hd : Word D) (j : SimpleClass C)
    (x : j.rep ⟶ F.obj (((A ⊗ B) ⊗ D) ⊗ Z)) :
    a.size _ j (x ≫ F.map (slide e A B D).hom) = a.size _ j x := by
  have hu := s.tensor (s.tensor (s.tensor ha hb) hd) hz
  have hv := s.tensor ha (s.tensor hz (s.tensor hb hd))
  obtain ⟨hf,hg⟩ := slide_good e hz he ha hb hd
  apply le_antisymm
  · exact (a.bound hu hv _ j x).trans (mul_le_of_le_one_right bot_le (t.norm_good hf))
  · have h := (a.bound hv hu (slide e A B D).inv j (x ≫ F.map (slide e A B D).hom)).trans
      (mul_le_of_le_one_right bot_le (t.norm_good hg))
    rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id] at h
    exact h

end CatLib.Frobenius.TensorCut
