/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:38:52 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordPowerCrossing
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # From a twisted crossing to tensor conjugation (EGNO 7.19.1)

Given F(X) ⊗ D ≅ D ⊗ G(X), cancel D on the left to obtain
G(X) ≅ (Dᘁ ⊗ F(X)) ⊗ D. The tensorator on the latter functor contracts
the adjacent D ⊗ Dᘁ by the inverse coevaluation. In the convention of
(7.64) the object named D in that formula is our Dᘁ.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.Radford

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type*} [Category* C] [MonoidalCategory C] {D : C} [HasRightDual D]

/-- Insert the coevaluation between the two factors. Its inverse is
contraction of the adjacent D and Dᘁ in a tensor product of conjugates. -/
def insertMiddle (hD : IsTensorInvertible D) (X Y : C) :
    (Dᘁ ⊗ (X ⊗ Y)) ⊗ D ≅ ((Dᘁ ⊗ X) ⊗ D) ⊗ ((Dᘁ ⊗ Y) ⊗ D) := by
  let := (hD.pairing_isIso (Dᘁ : C)).2
  exact whiskerRightIso (α_ _ _ _).symm D ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso ((ρ_ (Dᘁ ⊗ X)).symm ≪≫
      whiskerLeftIso (Dᘁ ⊗ X) (asIso (η_ D (Dᘁ))) ≪≫ (α_ _ _ _).symm) (Y ⊗ D) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm

/-- Cancel D by applying the crossing and then evaluating Dᘁ ⊗ D. -/
def cancelCrossing (hD : IsTensorInvertible D) {X Y : C} (s : X ⊗ D ≅ D ⊗ Y) :
    (Dᘁ ⊗ X) ⊗ D ≅ Y := by
  let := (hD.pairing_isIso (Dᘁ : C)).1
  exact α_ _ _ _ ≪≫ whiskerLeftIso (Dᘁ : C) s ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (asIso (ε_ D (Dᘁ))) Y ≪≫ λ_ Y

/-- Inserting a pair and cancelling the second crossing leaves exactly the
original crossing. This is the triangle identity for the chosen duals. -/
theorem insertMiddle_cancel (hD : IsTensorInvertible D) (X : C) {Y B : C}
    (s : Y ⊗ D ≅ D ⊗ B) :
    (insertMiddle hD X Y).hom ≫ ((Dᘁ ⊗ X) ⊗ D) ◁ (cancelCrossing hD s).hom =
      (α_ Dᘁ X Y).inv ▷ D ≫ (α_ (Dᘁ ⊗ X) Y D).hom ≫
        ((Dᘁ : C) ⊗ X) ◁ s.hom ≫ (α_ (Dᘁ ⊗ X) D B).inv := by
  dsimp only [insertMiddle, cancelCrossing, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, asIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((Dᘁ : C) ⊗ X) ◁ (η_ D (Dᘁ) ▷ (Y ⊗ D) ≫ (D ⊗ (Dᘁ : C)) ◁ s.hom) ⊗≫
        ((Dᘁ : C) ⊗ X) ◁ ((D ◁ ε_ D (Dᘁ)) ▷ B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Dᘁ : C) ⊗ X) ◁ s.hom ⊗≫
        ((Dᘁ : C) ⊗ X) ◁ ((η_ D (Dᘁ) ▷ D ⊗≫ D ◁ ε_ D (Dᘁ)) ▷ B) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable {F G : C ⥤ C}

/-- The actual tensor comparison of conjugation composed with F, obtained
by contracting the middle pair, then applying the tensor comparison of F. -/
def conjugationTensor (a : Tensorator F) (hD : IsTensorInvertible D) :
    Tensorator (F ⋙ tensorLeft (Dᘁ : C) ⋙ tensorRight D) :=
  fun X Y => (insertMiddle hD (F.obj X) (F.obj Y)).symm ≪≫
    whiskerRightIso (whiskerLeftIso (Dᘁ : C) (a X Y)) D

namespace Crossing

variable {a : Tensorator F} {b : Tensorator G} (s : Crossing a b D) (hD : IsTensorInvertible D)

/-- Conjugation is naturally isomorphic to the uncrossed functor. -/
def cancelIso : (F ⋙ tensorLeft (Dᘁ : C) ⋙ tensorRight D) ≅ G :=
  NatIso.ofComponents (fun X => cancelCrossing hD (s.iso X)) fun {X Y} f => by
    change ((Dᘁ : C) ◁ F.map f) ▷ D ≫ (cancelCrossing hD (s.iso Y)).hom =
      (cancelCrossing hD (s.iso X)).hom ≫ G.map f
    dsimp only [cancelCrossing, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, asIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ (Dᘁ : C) ◁ (F.map f ▷ D ≫ (s.iso Y).hom) ⊗≫
          ε_ D (Dᘁ) ▷ G.obj Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Dᘁ : C) ◁ (s.iso X).hom ⊗≫
          ((Dᘁ ⊗ D) ◁ G.map f ≫ ε_ D (Dᘁ) ▷ G.obj Y) ⊗≫ 𝟙 _ := by
        rw [s.natural]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-- The crossing hexagon gives the tensor diagram for cancellation. -/
theorem cancelIso_tensor (X Y : C) :
    (conjugationTensor a hD X Y).hom ≫ (s.cancelIso hD).hom.app (X ⊗ Y) =
      ((s.cancelIso hD).hom.app X ⊗ₘ (s.cancelIso hD).hom.app Y) ≫ (b X Y).hom := by
  apply (cancel_epi (insertMiddle hD (F.obj X) (F.obj Y)).hom).mp
  change (insertMiddle hD (F.obj X) (F.obj Y)).hom ≫
      (((insertMiddle hD (F.obj X) (F.obj Y)).inv ≫ ((Dᘁ : C) ◁ (a X Y).hom) ▷ D) ≫
        (cancelCrossing hD (s.iso (X ⊗ Y))).hom) =
    (insertMiddle hD (F.obj X) (F.obj Y)).hom ≫
      ((cancelCrossing hD (s.iso X)).hom ⊗ₘ (cancelCrossing hD (s.iso Y)).hom) ≫ (b X Y).hom
  rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_def', Category.assoc,
    ← Category.assoc (insertMiddle hD _ _).hom, insertMiddle_cancel hD (F.obj X) (s.iso Y)]
  dsimp only [cancelCrossing, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, asIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (Dᘁ : C) ◁ ((a X Y).hom ▷ D ≫ (s.iso (X ⊗ Y)).hom) ⊗≫
        ε_ D (Dᘁ) ▷ G.obj (X ⊗ Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Dᘁ : C) ◁ (F.obj X ◁ (s.iso Y).hom) ⊗≫
        (Dᘁ : C) ◁ ((s.iso X).hom ▷ G.obj Y) ⊗≫
        ((Dᘁ ⊗ D) ◁ (b X Y).hom ≫ ε_ D (Dᘁ) ▷ G.obj (X ⊗ Y)) ⊗≫ 𝟙 _ := by
      rw [s.tensor]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The orientation of the tensor isomorphism in EGNO (7.64). -/
def conjugationIso : G ≅ F ⋙ tensorLeft (Dᘁ : C) ⋙ tensorRight D := (s.cancelIso hD).symm

/-- The tensor diagram in the direction of EGNO (7.64). -/
theorem conjugationIso_tensor (X Y : C) :
    (b X Y).hom ≫ (s.conjugationIso hD).hom.app (X ⊗ Y) =
      ((s.conjugationIso hD).hom.app X ⊗ₘ (s.conjugationIso hD).hom.app Y) ≫
        (conjugationTensor a hD X Y).hom := by
  apply (cancel_mono ((s.cancelIso hD).hom.app (X ⊗ Y))).mp
  dsimp only [conjugationIso, Iso.symm_hom]
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc, s.cancelIso_tensor,
    ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app, Iso.inv_hom_id_app,
    id_tensorHom_id, Category.id_comp]

end Crossing
end CatLib.Radford
