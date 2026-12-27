/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:45:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ClassifyingDiagram
public import CatLib.FusionCategory.Grading.MarkedReindex
public import Mathlib.Algebra.Group.Shrink

@[expose] public section

/-!
# The classification of graded extensions by pointed maps

For a braided or unbraided fusion category B, a faithful grading with
a specified identification of its neutral component with B determines
a pointed map to the Brauer–Picard space. A model of the grading group
in the field universe suffices to form the balanced products. The
resulting classification applies to the original group.
-/

noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BrauerPicard CategoricalGroup
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
  {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

open Opposite Simplicial
open CategoricalGroup.Pentagon
namespace FusionGrading
variable {H : Type (u+2)} [Group H] (e : H ≃* G)
local notation "𝒟" => BrauerPicard.pentagon k B
local notation "𝒥" => SingleObj H
local notation "j₀" => SingleObj.star H
local notation "bp" => BrauerPicard.vertex k B
local notation "rev" => e.trans (MulEquiv.inv' G)

variable [Finite G]

variable (k B) in
/-- Classification with a chosen presentation of the group. -/
def pointedBrauerPicardClassification :
    MarkedModel.Classes k G B ≃
      PointedHomotopyClasses (nerveClassifyingSpace H) (BrauerPicard.space k B) :=
  (fixedBrauerPicardClassification k G B).trans
    ((FixedExtension.diagramClasses (e := e) k B).trans (Diagram.classification j₀ bp))

namespace FixedExtension

/-- The equivalence sends a marked extension to the geometric realization
of its products, with a path along a regular bimodule over the basepoint. -/
theorem pointedClassification_eq_iff (X : FixedExtension k G B)
    (c : PointedHomotopyClasses (nerveClassifyingSpace H) (BrauerPicard.space k B)) :
    pointedBrauerPicardClassification k B e X.realize.classOf = c ↔
      Diagram.Represents j₀ bp (X.classifyingDiagram e) c := by
  change Diagram.classification j₀ bp
    (diagramClasses k B e (fixedBrauerPicardClassification k G B
      ((fixedBrauerPicardClassification k G B).symm (Quotient.mk _ X)))) = c ↔ _
  rw [Equiv.apply_symm_apply, diagramClasses_mk, Diagram.classification_eq_iff]

end FixedExtension

namespace MarkedModel

/-- Extract a diagram over B, by base change along the marking. -/
def diagram (M : MarkedModel k G B) :=
  (FixedExtension.exists_extract M).choose.classifyingDiagram e

theorem pointedClassification_eq_iff (M : MarkedModel k G B)
    (c : PointedHomotopyClasses (nerveClassifyingSpace H) (BrauerPicard.space k B)) :
    pointedBrauerPicardClassification k B e M.classOf = c ↔
      Diagram.Represents j₀ bp (M.diagram e) c := by
  rw [← (FixedExtension.exists_extract M).choose_spec]
  exact (FixedExtension.exists_extract M).choose.pointedClassification_eq_iff e c

end MarkedModel

variable (k H B) [Finite H]

/-- The equivalence with exactly the same group on both sides. -/
def extensionClassification (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type (u+2)) [Group H] [Finite H]
    (B : Type (u+1)) [Category.{u} B] [FusionCategory k B] :
    MarkedModel.Classes k H B ≃
      PointedHomotopyClasses (nerveClassifyingSpace H) (BrauerPicard.space k B) :=
  let t : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let : Finite (Shrink.{u} H) := Finite.of_equiv H t.symm.toEquiv
  (MarkedModel.reindexEquiv k B t).trans (pointedBrauerPicardClassification k B t.symm)

namespace MarkedModel
variable {k H B} (M : MarkedModel k H B)

/-- A coherent diagram constructed from the actual homogeneous pieces
and their tensor product, transported back to the given group. -/
def extensionDiagram : (𝒟).Diagram 𝒥 :=
  let t : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let : Finite (Shrink.{u} H) := Finite.of_equiv H t.symm.toEquiv
  (M.reindex t).diagram t.symm

/-- The map of nerves before correcting the basepoint. -/
def extensionMap : CategoryTheory.nerve 𝒥 ⟶ BrauerPicard.nerve k B :=
  M.extensionDiagram.toMap

/-- A homotopy on the classifying space from the realization of
`extensionMap` to a pointed representative of `c`, carrying the
basepoint along a regular bimodule. -/
def IsClassifyingClass
    (c : PointedHomotopyClasses (nerveClassifyingSpace H) (BrauerPicard.space k B)) : Prop :=
  Diagram.Represents j₀ bp M.extensionDiagram c

theorem extensionClassification_eq_iff
    (c : PointedHomotopyClasses (nerveClassifyingSpace H) (BrauerPicard.space k B)) :
    extensionClassification k H B M.classOf = c ↔ M.IsClassifyingClass c := by
  let t : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let : Finite (Shrink.{u} H) := Finite.of_equiv H t.symm.toEquiv
  exact (M.reindex t).pointedClassification_eq_iff t.symm c

theorem existsUnique_classifyingClass :
    ∃! c, M.IsClassifyingClass c := by
  simp only [← extensionClassification_eq_iff]
  exact ⟨_, rfl, fun _ h => h.symm⟩

end MarkedModel
end FusionGrading
end CatLib
