/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:32:09 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedModules
public import CatLib.TensorCategory.Module.ModuleBaseChange

/-! # Computing an augmented extension in two stages

First apply F to the module. Then extend scalars in the target along
χ : F(A) → 𝟙. The tensorator identifies the two defining parallel pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (A : Mon C) (χ : F.mapMon.obj A ⟶ Mon.trivial D)
    [HasCoequalizers D]
local notation "B" => F.mapMon.obj A
local notation "t" => augmentedMonadAction F A χ
local notation "s" => scalarAction (B) χ
local notation "G" => laxImage F A

omit [HasCoequalizers D] in
theorem image_balance_iff (M : RightModules A.X) {Y : D} (u : F.obj M.A ⟶ Y) :
    F.map M.a ≫ u = (t).act.app M.A ≫ u ↔ ((G).obj M).a ≫ u = (s).act.app (F.obj M.A) ≫ u := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F M.A A.X)]
  change _ ↔ (Functor.LaxMonoidal.μ F M.A A.X ≫ F.map M.a) ≫ u = _
  rw [Category.assoc, scalarAction_app]
  change _ ≫ F.map M.a ≫ u = _ ≫ (Functor.OplaxMonoidal.δ F M.A A.X ≫ _ ≫ _) ≫ u ↔ _
  rw [Category.assoc, Functor.Monoidal.μ_δ_assoc]

/-- The stagewise and direct coequalizers represent the same quotient. -/
def augmentedImageIso (M : RightModules A.X) :
    (s).extension.obj ((G).obj M) ≅ (t).extension.obj M where
  hom := coequalizer.desc ((t).quotient M) ((image_balance_iff F A χ M _).mp ((t).balance M))
  inv := coequalizer.desc ((s).quotient ((G).obj M)) ((image_balance_iff F A χ M _).mpr ((s).balance ((G).obj M)))
  hom_inv_id := by
    apply (cancel_epi ((s).quotient ((G).obj M))).mp
    change coequalizer.π _ _ ≫ coequalizer.desc _ _ ≫ coequalizer.desc _ _ = _
    erw [coequalizer.π_desc_assoc, coequalizer.π_desc, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi ((t).quotient M)).mp
    change coequalizer.π _ _ ≫ coequalizer.desc _ _ ≫ coequalizer.desc _ _ = _
    erw [coequalizer.π_desc_assoc, coequalizer.π_desc, Category.comp_id]

@[reassoc] theorem quotient_augmentedImageIso (M : RightModules A.X) :
    (s).quotient ((G).obj M) ≫ (augmentedImageIso F A χ M).hom = (t).quotient M := coequalizer.π_desc ..

/-- First mapping modules along F and then applying the scalar extension implements
the original extension, naturally on all A-modules. -/
def augmentedImageComparison :
    (G) ⋙ (s).extension ≅ augmentedExtension F A χ :=
  NatIso.ofComponents (augmentedImageIso F A χ) (by
    intro M N f
    apply (cancel_epi ((s).quotient ((G).obj M))).mp
    change _ ≫ (s).map ((G).map f) ≫ _ = _ ≫ _ ≫ (t).map f
    rw [(s).quotient_map_assoc, quotient_augmentedImageIso, ← Category.assoc,
      quotient_augmentedImageIso, (t).quotient_map]
    rfl)

end CatLib.RightModules

