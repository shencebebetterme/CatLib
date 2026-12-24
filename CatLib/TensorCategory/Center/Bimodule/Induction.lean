/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:27:55 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.InducedCrossing
public import CatLib.TensorCategory.Center.Bimodule.Coherence
public import CatLib.TensorCategory.Center.Bimodule.Presentation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Induction from the center of the base to the center of bimodules

The hexagon descends through the balancing projection. Induction
does not use faithful flatness or equalizers.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable (A) (Z : Center C)
local notation "P" => inducedModule A Z
local notation "i" => generator A Z
variable (M N : Modules A)

theorem crossing_natural {M N : Modules A} (f : M ⟶ N) :
    ((P) ◁ f) ≫ (crossing A Z N).hom = (crossing A Z M).hom ≫ f ▷ (P) := by
  apply Bimod.Hom.ext
  change ((P) ◁ f).hom ≫ _ = (crossing A Z M).hom.hom ≫ (f ▷ (P)).hom
  apply (cancel_epi (front (P) (i) M)).mp
  rw [front_map_assoc, on_generator, Z.2.naturality_assoc, on_generator_assoc, back_map]

theorem crossing_product :
    (α_ (P) M N).hom ≫ (crossing A Z (M ⊗ N)).hom ≫ (α_ M N (P)).hom =
      (crossing A Z M).hom ▷ N ≫ (α_ M (P) N).hom ≫ M ◁ (crossing A Z N).hom := by
  apply Bimod.Hom.ext
  change (α_ (P) M N).hom.hom ≫ (crossing A Z (M ⊗ N)).hom.hom ≫ (α_ M N (P)).hom.hom =
    ((crossing A Z M).hom ▷ N).hom ≫ (α_ M (P) N).hom.hom ≫ (M ◁ (crossing A Z N).hom).hom
  apply (cancel_epi (q ((P) ⊗ M) N)).mp
  apply (cancel_epi (front (P) (i) M ▷ N.X)).mp
  rw [front_assoc_assoc, on_generator_assoc, Z.2.naturality_assoc, back_assoc,
    Z.2.monoidal_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, q_first_assoc,
    ← comp_whiskerRight_assoc, on_generator, comp_whiskerRight, assoc,
    middle_assoc_assoc, q_second,
    ← whiskerLeft_comp_assoc M.X (front (P) (i) N), on_generator, whiskerLeft_comp, assoc]

/-- Schauenburg induction at the level of central objects. -/
def induce : Center (Modules A) :=
  ⟨(P), {
    β := crossing A Z
    naturality := fun f => crossing_natural A Z f
    monoidal := fun M N => by
      apply (cancel_epi (α_ (P) M N).hom).mp
      apply (cancel_mono (α_ M N (P)).hom).mp
      simp only [assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, comp_id]
      exact crossing_product A Z M N }⟩

theorem induction_presents : Presents Z (induce A Z) (i) where
  free := generator_right_iso A Z
  crossing := on_generator A Z

end CatLib.BimoduleCenter
