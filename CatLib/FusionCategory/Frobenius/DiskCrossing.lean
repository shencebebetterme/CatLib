/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:49:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskChambers
public import CatLib.FusionCategory.Frobenius.CoinvariantTwist
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Changing the cyclic cut by a crossing on disk quotients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]


open BraidedCategory FusionCenter

variable (t : BraidingTwist C) {X Y : C}

theorem crossing_cup (h : t.θ.hom.app X = 𝟙 X) :
    rotationCup t.toPivotal X = η_ X (Xᘁ) ≫ (β_ (Xᘁ : C) X).inv := by
  have e := rightDualIso_coevaluation (BraidedCategory.exactPairing_swap X (Xᘁ : C))
    (RightRigidCategory.rightDual (Xᘁ : C)).exact
  change (η_ X (Xᘁ) ≫ (β_ (Xᘁ : C) X).inv) ≫ (Xᘁ : C) ◁ (drinfeldIso X).hom =
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) at e
  have hi : t.θ.inv.app X = 𝟙 X := by
    have hh := t.θ.hom_inv_id_app X
    erw [h,Category.id_comp] at hh
    exact hh
  change η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫
    (Xᘁ : C) ◁ ((drinfeldIso X).inv ≫ t.θ.inv.app X) = _
  erw [← e,hi,Category.comp_id,Category.assoc,← whiskerLeft_comp,
    Iso.hom_inv_id,whiskerLeft_id,Category.comp_id]

theorem rotate_free (h : t.θ.hom.app X = 𝟙 X) (v : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm t.toPivotal X Y v = v ≫ (β_ Y X).inv := by
  let R := (Xᘁ : C)
  have cup : rotateForm t.toPivotal X R (η_ X R) = rotationCup t.toPivotal X := by
    calc
      _ = rotationCup t.toPivotal X ⊗≫ (R ◁ η_ X R ⊗≫ ε_ X R ▷ R) ▷ X ⊗≫
          𝟙 (R ⊗ X) := by dsimp only [rotateForm,rotateFormWith,R]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  obtain ⟨f,hf⟩ := (tensorLeftHomEquiv (𝟙_ C) X R Y).surjective v
  have ev : v = η_ X R ≫ X ◁ ((ρ_ R).inv ≫ f) := by
    rw [← hf]
    dsimp only [tensorLeftHomEquiv,Equiv.coe_fn_mk]
    monoidal
  rw [ev,rotateForm_natural_rest,cup,crossing_cup t h,Category.assoc,Category.assoc,
    braiding_inv_naturality_right]

theorem rotate_last_free (h : t.θ.hom.app Y = 𝟙 Y) (v : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm t.toPivotal X Y v = v ≫ (β_ X Y).hom := by
  have e := Hochschild.rotate_twice t.toPivotal v
  rw [rotate_free t h] at e
  exact (Iso.comp_inv_eq _).mp e

theorem twist_part (h : t.θ.hom.app (⨁ F) = 𝟙 _) (a : Index I) :
    t.θ.hom.app (part F a) = 𝟙 _ := by
  let f := fromPiece F a.1 a.2.val
  apply (cancel_mono f).mp
  have e : f ≫ t.θ.hom.app (obj (⨁ F) a.1) = t.θ.hom.app (part F a) ≫ f :=
    t.θ.hom.naturality f
  rw [← e,twist_obj _ t h,Category.id_comp,Category.comp_id]

end CatLib.Frobenius.Disk
