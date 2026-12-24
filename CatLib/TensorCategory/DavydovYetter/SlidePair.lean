/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:24:28 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.SlideNaturality
public import CatLib.TensorCategory.DavydovYetter.ProjectionLetter
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Sliding a central pairing through the input word
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable {n m : ℕ} {P P' R R' Q B W : D}
  [MonoidalCategory C] [F.Monoidal] {V U : RelativeCenter F} (e : V ⊗ U ⟶ 𝟙_ (RelativeCenter F))

/-- Apply a pairing to the two rightmost factors. -/
def cap (P : D) : (P ⊗ V.1) ⊗ U.1 ⟶ P :=
  (α_ P _ _).hom ≫ P ◁ e.f ≫ (ρ_ P).hom

@[reassoc]
theorem cap_natural (a : P ⟶ Q) :
    a ▷ V.1 ▷ U.1 ≫ cap e Q = cap e P ≫ a := by
  unfold cap
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, assoc, assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (rightUnitor_naturality a))

theorem pair_cross (X : C) :
    (cross U V.1 X).hom ≫ (V.2.β X).hom ▷ U.1 ≫ cap e (F.obj X) =
      e.f ▷ F.obj X ≫ (λ_ _).hom := by
  have h := e.comm X
  rw [tensor_cross] at h
  change e.f ▷ F.obj X ≫ (λ_ _).hom ≫ (ρ_ _).inv = _ at h
  unfold cap
  rw [← assoc (e.f ▷ _), Iso.comp_inv_eq] at h
  simpa only [assoc] using h.symm

theorem cross_cap (P : D) (X : C) :
    (cross U (P ⊗ V.1) X).hom ≫ (cross V P X).hom ▷ U.1 ≫ cap e (P ⊗ F.obj X) =
      cap e P ▷ F.obj X := by
  calc
    _ = 𝟙 _ ⊗≫ P ◁ ((cross U V.1 X).hom ≫ (V.2.β X).hom ▷ U.1 ≫ cap e (F.obj X)) ⊗≫ 𝟙 _ := by
      simp only [cross_hom, cap]
      monoidal
    _ = _ := by rw [pair_cross]; unfold cap; monoidal

@[reassoc]
theorem slide_cap (P : D) (w : Word C n) :
    (slide U (P ⊗ V.1) w).hom ≫ (slide V P w).hom ▷ U.1 ≫ cap e (product F n P w) =
      onWord F (cap e P) w := by
  induction n generalizing P with
  | zero =>
    change 𝟙 _ ≫ (𝟙 _ ▷ U.1) ≫ _ = _
    rw [id_whiskerRight, id_comp, id_comp]
    rfl
  | succ n ih =>
    simp only [slide, Iso.trans_hom, asIso_hom, onWord, comp_whiskerRight, assoc]
    erw [slide_natural_assoc, ih, onWord_comp, onWord_comp, cross_cap]

end CatLib.DavydovYetter.Bar
