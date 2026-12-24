/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:57:48 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Extraction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Separating a coend variable reflects naturality in all other variables
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable {I : Type*} [Category* I] {L B H : I ⥤ D} {R Q : D} {n : ℕ}
variable (p : HopfDouble.Universal L B) (b : B ⋙ tensorRight R ≅ H)

variable [RightRigidCategory D]

theorem spread_source {X Y : C} (f : X ⟶ Y) (t : Family F (n+1) p.obj R Q) (i : I) :
    spread (p.tensor (F.obj X)) (shiftIso b (F.obj Y))
      (change (p.obj ◁ F.map f) (𝟙 _) (atHead t Y)) i =
    change (L.obj i ◁ F.map f) (𝟙 _) (atHead (spread p b t i) Y) := by
  rw [spread_head]
  unfold spread
  rw [prepend_change, change_prepend, comp_id, whiskerLeft_id, id_comp]
  change prepend (B.obj i) ((p.part.app i ▷ _ ≫ (α_ _ _ _).hom) ≫ _) _ _ =
    prepend (B.obj i) (_ ≫ p.part.app i ▷ _ ≫ (α_ _ _ _).hom) _ _
  erw [whisker_exchange_assoc, associator_naturality_right, assoc]

theorem spread_target {X Y : C} (f : X ⟶ Y) (t : Family F (n+1) p.obj R Q) (i : I) :
    spread (p.tensor (F.obj X)) (shiftIso b (F.obj Y))
      (change (𝟙 _) (R ◁ F.map f) (atHead t X)) i =
    change (𝟙 _) (H.obj i ◁ F.map f) (atHead (spread p b t i) X) := by
  rw [spread_head]
  unfold spread
  rw [prepend_change, change_prepend, id_comp, whiskerLeft_id, comp_id]
  change prepend (B.obj i) _ (_ ≫ (α_ _ _ _).inv ≫ b.hom.app i ▷ _) _ =
    prepend (B.obj i) _ (((α_ _ _ _).inv ≫ b.hom.app i ▷ _) ≫ _) _
  rw [associator_inv_naturality_right_assoc, whisker_exchange, assoc]

theorem spread_natural_iff (t : Family F n p.obj R Q) :
    (∀ i, Natural (spread p b t i)) ↔ Natural t := by
  induction n generalizing L H R with
  | zero => exact ⟨fun _ => True.intro, fun _ _ => True.intro⟩
  | succ n ih =>
    constructor
    · intro h
      constructor
      · intro X
        apply (ih (p.tensor (F.obj X)) (shiftIso b (F.obj X)) (atHead t X)).mp
        exact fun i => (h i).1 X
      · intro X Y f
        apply spread_injective (p.tensor (F.obj X)) (shiftIso b (F.obj Y))
        funext i
        erw [spread_source, spread_target]
        exact (h i).2 f
    · intro h i
      constructor
      · intro X
        rw [spread_head]
        exact (ih _ _ _).mpr (h.1 X) i
      · intro X Y f
        rw [← spread_source, ← spread_target, h.2 f]
        rfl

end CatLib.DavydovYetter.Bar
