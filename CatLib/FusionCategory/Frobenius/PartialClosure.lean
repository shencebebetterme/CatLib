/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:41:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FramedWords
public import CatLib.FusionCategory.Center.TransferMonodromy

/-! # Partial closure with different open source and target -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

open scoped MonoidalCategory

variable {X Y Z U : C}

def close (f : X ⊗ U ⟶ Y ⊗ U) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ U (Uᘁ) ≫ (α_ X U (Uᘁ : C)).inv ≫ f ▷ (Uᘁ : C) ≫
    (α_ Y U (Uᘁ : C)).hom ≫ Y ◁ pivotalCap r.toBraidingTwist.toPivotal U ≫ (ρ_ Y).hom

theorem close_pre (f : X ⟶ Y) (g : Y ⊗ U ⟶ Z ⊗ U) :
    close r (f ▷ U ≫ g) = f ≫ close r g := by
  calc
    _ = 𝟙 X ⊗≫ (X ◁ η_ U (Uᘁ) ≫ f ▷ (U ⊗ (Uᘁ : C))) ⊗≫ g ▷ (Uᘁ : C) ⊗≫
        Z ◁ pivotalCap r.toBraidingTwist.toPivotal U ⊗≫ 𝟙 Z := by unfold close; monoidal
    _ = _ := by rw [whisker_exchange]; unfold close; monoidal

theorem close_post (f : X ⊗ U ⟶ Y ⊗ U) (g : Y ⟶ Z) :
    close r (f ≫ g ▷ U) = close r f ≫ g := by
  calc
    _ = 𝟙 X ⊗≫ X ◁ η_ U (Uᘁ) ⊗≫ f ▷ (Uᘁ : C) ⊗≫
        (g ▷ (U ⊗ (Uᘁ : C)) ≫ Z ◁ pivotalCap r.toBraidingTwist.toPivotal U) ⊗≫ 𝟙 Z := by
      unfold close
      monoidal
    _ = _ := by rw [← whisker_exchange]; unfold close; monoidal

theorem close_left (X : C) (f : Y ⊗ U ⟶ Z ⊗ U) :
    close r ((α_ X Y U).hom ≫ X ◁ f ≫ (α_ X Z U).inv) = X ◁ close r f := by
  unfold close
  monoidal

theorem close_trace (f : X ⊗ U ⟶ X ⊗ U) :
    ribbonTrace ℂ r X (close r f) = ribbonTrace ℂ r (X ⊗ U) f :=
  congrArg (TensorCategory.unitEndEquiv C ℂ).symm
    (trace_partial_right r.toBraidingTwist.toPivotal f).symm


end CatLib.Frobenius.Alexander
