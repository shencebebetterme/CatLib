/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:48:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutSlide

/-! # Matching the two subspaces after moving the unfiltered word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (c : TensorCut C) (X Y : C) (j : SimpleClass C) (e : HalfBraiding (X ⊗ Y))
    {P B : C} (q : P ⟶ B) (D : C)

def shifted (D : C) := tensorRight D ⋙ tensorRight (X ⊗ Y) ⋙ c.F

def restore (A B D : C) := Linear.rightComp k j.rep (c.F.map (slide e A B D).hom)

theorem restore_bijective (A B D : C) : Function.Bijective (c.restore (k := k) X Y j e A B D) := by
  let r := c.F.mapIso (slide e A B D)
  refine ⟨fun x y h => (cancel_mono r.hom).mp h, fun y => ⟨y ≫ r.inv, ?_⟩⟩
  change (_ ≫ _) ≫ r.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem restore_nat {A B D A' B' D' : C} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D')
    (x : j.rep ⟶ c.F.obj (((A ⊗ B) ⊗ D) ⊗ (X ⊗ Y))) :
    c.restore (k := k) X Y j e A' B' D' (x ≫ c.F.map (((f ⊗ₘ g) ⊗ₘ h) ▷ (X ⊗ Y))) =
      c.move (k := k) X Y j f (g ⊗ₘ h) (c.restore (k := k) X Y j e A B D x) := by
  simp only [restore, move, Linear.rightComp_apply, sides, Category.assoc, ← c.F.map_comp, slide_nat]

local notation "m" => c.move (k := k) X Y j
local notation "r" => c.restore (k := k) X Y j e

theorem restore_killed :
    (ScalarLift.killed (k := k) q (c.shifted X Y D) j.rep).map (r P (Pᘁ : C) D) =
      c.killed (k := k) X Y j q ((Pᘁ : C) ⊗ D) := by
  have eq (x : j.rep ⟶ (c.shifted X Y D).obj (P ⊗ (Pᘁ : C))) :
      x ∈ ScalarLift.killed (k := k) q (c.shifted X Y D) j.rep ↔
        r P (Pᘁ : C) D x ∈ c.killed (k := k) X Y j q ((Pᘁ : C) ⊗ D) := by
    have ht := c.restore_nat X Y j e q (𝟙 (Pᘁ : C)) (𝟙 D) x
    rw [id_tensorHom_id, tensorHom_id, tensorHom_id] at ht
    change x ≫ (c.shifted X Y D).map (q ▷ (Pᘁ : C)) = 0 ↔
      m q (𝟙 ((Pᘁ : C) ⊗ D)) (r P (Pᘁ : C) D x) = 0
    erw [← ht, map_eq_zero_iff _ (c.restore_bijective (k := k) X Y j e B (Pᘁ : C) D).1]
    rfl
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (eq x).mp hx
  · obtain ⟨x,rfl⟩ := (c.restore_bijective (k := k) X Y j e P (Pᘁ : C) D).2 y
    exact fun h => ⟨x,(eq x).mpr h,rfl⟩

theorem restore_image :
    (ScalarLift.dualImage (k := k) q (c.shifted X Y D) j.rep).map (r P (Pᘁ : C) D) =
      c.image (k := k) X Y j P ((qᘁ : (Bᘁ : C) ⟶ (Pᘁ : C)) ▷ D) := by
  have eq (x : j.rep ⟶ (c.shifted X Y D).obj (P ⊗ (Bᘁ : C))) :
      r P (Pᘁ : C) D (x ≫ (c.shifted X Y D).map (P ◁ qᘁ)) =
        m (𝟙 P) ((qᘁ : (Bᘁ : C) ⟶ (Pᘁ : C)) ▷ D) (r P (Bᘁ : C) D x) := by
    have ht := c.restore_nat X Y j e (𝟙 P) (qᘁ : (Bᘁ : C) ⟶ (Pᘁ : C)) (𝟙 D) x
    rw [id_tensorHom, tensorHom_id, tensorHom_id] at ht
    exact ht
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, (eq x).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := (c.restore_bijective (k := k) X Y j e P (Bᘁ : C) D).2 x
    exact ⟨_,⟨z,rfl⟩,eq z⟩

end CatLib.Frobenius.TensorCut
