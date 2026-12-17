/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:04:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PartialTrace
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import CatLib.FusionCategory.Center.UnitHalfBraiding

/-! # Duality comparisons for the central functor of Proposition 6.1

A strong monoidal functor already carries the chosen right dual to
a right dual. Compatibility with the pivot gives the other cap.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D] [MonoidalCategory E]
    [RightRigidCategory D] [RightRigidCategory E] (F : D ⥤ E) [F.Monoidal]

/-- The canonical comparison between the image of the dual and the dual of the image. -/
def comparison (A : D) : F.obj (Aᘁ : D) ≅ (F.obj A)ᘁ :=
  rightDualIso (mapExactPairing F A (Aᘁ)) HasRightDual.exact

theorem comparison_cup (A : D) :
    (ε F ≫ F.map (η_ A (Aᘁ)) ≫ δ F A (Aᘁ)) ≫ F.obj A ◁ (comparison F A).hom =
      η_ (F.obj A) ((F.obj A)ᘁ) :=
  rightDualIso_coevaluation (mapExactPairing F A (Aᘁ)) HasRightDual.exact

theorem comparison_eval (A : D) :
    (comparison F A).hom ▷ F.obj A ≫ ε_ (F.obj A) ((F.obj A)ᘁ) =
      μ F (Aᘁ) A ≫ F.map (ε_ A (Aᘁ)) ≫ η F :=
  rightDualIso_evaluation (mapExactPairing F A (Aᘁ)) HasRightDual.exact

/-- The double-dual square for a pivotal functor. -/
def PreservesPivot (q : PivotalStructure D) (p : PivotalStructure E) : Prop :=
  ∀ A : D, F.map (q.iso.hom.app A) ≫ (comparison F (Aᘁ)).hom =
    p.iso.hom.app (F.obj A) ≫ ((comparison F A).hom)ᘁ

theorem comparison_cap {q : PivotalStructure D} {p : PivotalStructure E}
    (h : PreservesPivot F q p) (A : D) :
    F.obj A ◁ (comparison F A).hom ≫ pivotalCap p (F.obj A) =
      μ F A (Aᘁ) ≫ F.map (pivotalCap q A) ≫ η F := by
  unfold pivotalCap
  erw [F.map_comp, Category.assoc (F.map _), ← μ_natural_left_assoc,
    ← comparison_eval, ← comp_whiskerRight_assoc, h, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation]
  exact whisker_exchange_assoc _ _ _

/-- Change the target presentation along an arbitrary isomorphism. -/
def presentDual {A : D} {X : E} (e : F.obj A ≅ X) : F.obj (Aᘁ : D) ≅ (Xᘁ : E) :=
  comparison F A ≪≫
    ⟨e.invᘁ, e.homᘁ, by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id],
      by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]⟩

theorem present_cup {A : D} {X : E} (e : F.obj A ≅ X) :
    (ε F ≫ F.map (η_ A (Aᘁ)) ≫ δ F A (Aᘁ)) ≫ (e.hom ⊗ₘ (presentDual F e).hom) =
      η_ X (Xᘁ) := by
  rw [tensorHom_def', presentDual, Iso.trans_hom, whiskerLeft_comp, ← Category.assoc,
    ← Category.assoc, comparison_cup, coevaluation_comp_rightAdjointMate,
    Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

theorem present_eval {A : D} {X : E} (e : F.obj A ≅ X) :
    ((presentDual F e).hom ⊗ₘ e.hom) ≫ ε_ X (Xᘁ) =
      μ F (Aᘁ) A ≫ F.map (ε_ A (Aᘁ)) ≫ η F := by
  rw [tensorHom_def, Category.assoc, ← rightAdjointMate_comp_evaluation,
    ← comp_whiskerRight_assoc, presentDual, Iso.trans_hom, Category.assoc,
    ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id, Category.comp_id,
    comparison_eval]

theorem present_cap {q : PivotalStructure D} {p : PivotalStructure E}
    (h : PreservesPivot F q p) {A : D} {X : E} (e : F.obj A ≅ X) :
    (e.hom ⊗ₘ (presentDual F e).hom) ≫ pivotalCap p X =
      μ F A (Aᘁ) ≫ F.map (pivotalCap q A) ≫ η F := by
  rw [tensorHom_def', Category.assoc, ← pivotalCap_dinatural, ← whiskerLeft_comp_assoc,
    presentDual, Iso.trans_hom, Category.assoc, ← comp_rightAdjointMate,
    Iso.hom_inv_id, rightAdjointMate_id, Category.comp_id, comparison_cap F h]

end CatLib.Frobenius.CentralNorm
