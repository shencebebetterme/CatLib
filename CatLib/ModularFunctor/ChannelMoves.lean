/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:41:57 +08:00
-/
module

public import CatLib.ModularFunctor.BlockSewing

/-! # Ribbon moves on the channels of a separating cut

The two halves may be tensor words with any number of boundary or
handle labels. We calculate actual linear equivalences on the direct
sum of tensor products. No choices of trivalent bases are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {X Y X' Y' X'' Y'' : C}

local notation "L" => SimpleClass C

omit [IsAlgClosed k] [Fintype L] in
theorem openLast_natural {A : C} (x : 𝟙_ C ⟶ X ⊗ (Aᘁ : C)) (f : X ⟶ X') :
    openLast k X' A (x ≫ f ▷ (Aᘁ : C)) = openLast k X A x ≫ f := by
  let t (B : C) := tensorRightHomEquiv (𝟙_ C) A (Aᘁ : C) B
  have h : (t X').symm (x ≫ f ▷ (Aᘁ : C)) = (t X).symm x ≫ f := by
    apply (t X').injective
    unfold t
    rw [Equiv.apply_symm_apply, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply]
  simp only [openLast, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_hom,
    Category.comp_id, Category.assoc]
  exact congrArg ((λ_ A).inv ≫ ·) h

/-- Change the labels on both components before or after sewing. -/
theorem sewSeparating_natural (i : L) (x : 𝟙_ C ⟶ X ⊗ (i.repᘁ : C))
    (y : 𝟙_ C ⟶ i.rep ⊗ Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    sewSeparating k X' Y' (DirectSum.lof k _ _ i
      ((x ≫ f ▷ (i.repᘁ : C)) ⊗ₜ[k] (y ≫ i.rep ◁ g))) =
      sewSeparating k X Y (DirectSum.lof k _ _ i (x ⊗ₜ[k] y)) ≫ (f ⊗ₘ g) := by
  rw [sewSeparating_single, sewSeparating_single, openLast_natural,
    comp_whiskerRight, tensorHom_def', Category.assoc, Category.assoc, whisker_exchange_assoc]

/-- Sew the source cut, apply a move to the word, and cut at the
target seam. The associator gives the fusion move. -/
def channelMove (e : X ⊗ Y ≅ X' ⊗ Y') :
    (⨁ i : L, separatingChannel k X Y i) ≃ₗ[k] (⨁ i : L, separatingChannel k X' Y' i) :=
  sewSeparating k X Y ≪≫ₗ Linear.homCongr k (Iso.refl _) e ≪≫ₗ (sewSeparating k X' Y').symm

theorem sew_channelMove (e : X ⊗ Y ≅ X' ⊗ Y') (x) :
    sewSeparating k X' Y' (channelMove k e x) = sewSeparating k X Y x ≫ e.hom := by
  simp [channelMove, Linear.homCongr_apply]

/-- Two changes of cut cancel the entire intermediate sum of channels. -/
theorem channelMove_trans (e : X ⊗ Y ≅ X' ⊗ Y') (f : X' ⊗ Y' ≅ X'' ⊗ Y'') :
    channelMove k e ≪≫ₗ channelMove k f = channelMove k (e ≪≫ f) := by
  apply LinearEquiv.ext
  intro x
  apply (sewSeparating k _ _).injective
  rw [LinearEquiv.trans_apply, sew_channelMove, sew_channelMove, sew_channelMove, Category.assoc]
  rfl

/-- The fusion move on the direct sums of cut blocks satisfies pentagon. -/
theorem channelMove_pentagon (A B D E : C) :
    channelMove k ((α_ A B D) ▷ᵢ E) ≪≫ₗ channelMove k (α_ A (B ⊗ D) E) ≪≫ₗ
        channelMove k (A ◁ᵢ (α_ B D E)) =
      channelMove k (α_ (A ⊗ B) D E) ≪≫ₗ channelMove k (α_ A B (D ⊗ E)) := by
  simp only [channelMove_trans]
  congr 1
  apply Iso.ext
  simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using
    MonoidalCategory.pentagon A B D E

variable [BraidedCategory C]

theorem channelMove_hexagon (A B D : C) :
    channelMove k (α_ A B D) ≪≫ₗ channelMove k (β_ A (B ⊗ D)) ≪≫ₗ channelMove k (α_ B D A) =
      channelMove k ((β_ A B) ▷ᵢ D) ≪≫ₗ channelMove k (α_ B A D) ≪≫ₗ
        channelMove k (B ◁ᵢ (β_ A D)) := by
  simp only [channelMove_trans]
  congr 1
  apply Iso.ext
  simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using
    hexagon_forward A B D

theorem channelMove_hexagon_reverse (A B D : C) :
    channelMove k (α_ A B D).symm ≪≫ₗ channelMove k (β_ (A ⊗ B) D) ≪≫ₗ
        channelMove k (α_ D A B).symm =
      channelMove k (A ◁ᵢ (β_ B D)) ≪≫ₗ channelMove k (α_ A D B).symm ≪≫ₗ
        channelMove k ((β_ A D) ▷ᵢ B) := by
  simp only [channelMove_trans]
  congr 1
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc] using hexagon_reverse A B D

/-- Balancing computes a turn enclosing both halves as two half twists
followed by the individual turns. -/
theorem channelMove_twist (r : RibbonStructure C) (A B : C) :
    channelMove k (r.θ.app (A ⊗ B)) =
      channelMove k (β_ A B) ≪≫ₗ channelMove k (β_ B A) ≪≫ₗ
        channelMove k (r.θ.app A ⊗ᵢ r.θ.app B) := by
  simp only [channelMove_trans]
  congr 1
  apply Iso.ext
  simp only [Iso.trans_hom, tensorIso_hom, Category.assoc]
  exact r.tensor.app_tensor A B

end CatLib.ModularFunctor
