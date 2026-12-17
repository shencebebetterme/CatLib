/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:17:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutSplitting
public import CatLib.FusionCategory.Frobenius.MiddleDefect

/-! # The reference norm splits the actual two middle filtrations

Reassociate across the cut between the quotient and its dual. They
then act on opposite factors, so contractive left projections imply
the exact addition quotient required by the contraction estimate.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ScalarLift
open CategoryTheory MonoidalCategory Limits Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (L D R : C) {P B Y : C}


def cutIso (M N : C) : (around (k := k) L D R).obj (M ⊗ N) ≅ (L ⊗ M) ⊗ (N ⊗ (D ⊗ R)) :=
  whiskerLeftIso L ((α_ (M ⊗ N) D R) ≪≫ (α_ M N (D ⊗ R))) ≪≫ (α_ L M _).symm


theorem cutIso_left (f : P ⟶ B) (N : C) :
    (around (k := k) L D R).map (f ▷ N) ≫ (cutIso (k := k) L D R B N).hom = (cutIso (k := k) L D R P N).hom ≫ (L ◁ f) ▷ (N ⊗ (D ⊗ R)) := by
  change L ◁ ((f ▷ N) ▷ D ▷ R) ≫ _ = _
  simp only [cutIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← whiskerLeft_comp, associator_naturality_left_assoc,
    associator_naturality_left, ← Category.assoc, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle, Category.assoc]

theorem cutIso_right (M : C) (f : P ⟶ B) :
    (around (k := k) L D R).map (M ◁ f) ≫ (cutIso (k := k) L D R M B).hom = (cutIso (k := k) L D R M P).hom ≫ (L ⊗ M) ◁ (f ▷ (D ⊗ R)) := by
  change L ◁ ((M ◁ f) ▷ D ▷ R) ≫ _ = _
  simp only [cutIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← whiskerLeft_comp, associator_naturality_left_assoc,
    associator_naturality_middle, ← Category.assoc, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right, Category.assoc]

variable {κ : Type*} [Fintype κ] (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

include hv in
theorem middle_splits (q : P ⟶ B) [IsSplitEpi q]
    (d : Basis κ k (Y ⟶ (around (k := k) L D R).obj (P ⊗ (Pᘁ : C))))
    (hn : LeftSplit (L ⊗ P) ((Pᘁ : C) ⊗ (D ⊗ R))
      (fun z : Y ⟶ _ => coordSupNorm v d (z ≫ (cutIso (k := k) L D R P (Pᘁ : C)).inv))) :
    SplitsSum v d (killed (k := k) q (around (k := k) L D R) Y) (dualImage (k := k) q (around (k := k) L D R) Y) := by
  let : IsSplitEpi (L ◁ q) :=
    IsSplitEpi.mk' ⟨L ◁ section_ q, by rw [← whiskerLeft_comp, IsSplitEpi.id, whiskerLeft_id]⟩
  apply LeftSplit.splitsSum v hv d _ _ (cutIso (k := k) L D R P (Pᘁ : C)) hn (L ◁ q) ((qᘁ : (Bᘁ : C) ⟶ (Pᘁ : C)) ▷ (D ⊗ R))
  · intro z
    change z ≫ (around (k := k) L D R).map (q ▷ (Pᘁ : C)) = 0 ↔ _
    rw [Category.assoc, ← cutIso_left, ← Category.assoc]
    exact ⟨fun h => by rw [h, zero_comp],
      fun h => (cancel_mono (cutIso (k := k) L D R B (Pᘁ : C)).hom).mp (by rw [h, zero_comp])⟩
  · intro z
    change (∃ y, y ≫ (around (k := k) L D R).map (P ◁ (qᘁ : (Bᘁ : C) ⟶ (Pᘁ : C))) = z) ↔ _
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y ≫ (cutIso (k := k) L D R P (Bᘁ : C)).hom, by rw [Category.assoc, ← cutIso_right, Category.assoc]⟩
    · rintro ⟨y, hy⟩
      refine ⟨y ≫ (cutIso (k := k) L D R P (Bᘁ : C)).inv, (cancel_mono (cutIso (k := k) L D R P (Pᘁ : C)).hom).mp ?_⟩
      rw [Category.assoc, cutIso_right, Category.assoc, Iso.inv_hom_id_assoc, hy]

end CatLib.Frobenius.ScalarLift
