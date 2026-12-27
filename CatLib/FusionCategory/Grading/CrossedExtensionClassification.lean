/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:21:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedClassesDiagram
public import CatLib.FusionCategory.Grading.ChargedClassification
public import CatLib.FusionCategory.Grading.CrossedExtensionReindex
public import CatLib.FusionCategory.Morita.PicardSpace
public import CatLib.AlgebraicTopology.CategoricalGroup.Representatives
public import CatLib.AlgebraicTopology.ClassifyingSpace
public import Mathlib.Algebra.Group.Shrink

@[expose] public section

/-!
# Braided crossed extensions and pointed maps to the Picard space

Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*,
Theorem 7.12. Equivalences respect the identification of the neutral
category. The representative is the realization of the diagram of
its homogeneous components. The argument works for degenerate braidings.
-/

noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroup
open PicardModule
open scoped CategoryTheory.Prod Classical
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
open FusionGrading
open CategoricalGroup.Pentagon
variable {G : Type u} [Group G]
local notation "𝒟" => PicardModule.pentagon k C
local notation "ℬ" => BrauerPicard.pentagon k C
variable {H : Type (u+2)} [Group H] (e : H ≃* G)
local notation "𝒥" => SingleObj H
local notation "j₀" => SingleObj.star H
local notation "bp" => PicardModule.vertex k C
local notation "rev" => e.trans (MulEquiv.inv' G)

section
variable [Finite G]

variable (k C) in
/-- Classification with a specified group of degrees in the universe
of the base field, and an isomorphic group for the classifying space. -/
def pointedPicardClassification :
    BraidedCrossedExtension.Classes k G C ≃
      PointedHomotopyClasses (nerveClassifyingSpace H) (PicardModule.space k C) :=
  (ChargedExtension.classesEquiv k G C).symm.trans
    ((ChargedExtension.diagramClasses k C e).trans (Diagram.classification j₀ bp))

/-- Any realization by charged products and any positive presentation
of those products give the same pointed homotopy class. -/
theorem FusionGrading.ChargedExtension.Realizes.classification_eq_iff
    {X : ChargedExtension k G C} {E : BraidedCrossedExtension k G C} (h : X.Realizes E)
    {x : (𝒟).Diagram (SingleObj Gᵐᵒᵖ)} (s : X.Presents x)
    (c : PointedHomotopyClasses (nerveClassifyingSpace H) (PicardModule.space k C)) :
    pointedPicardClassification k C e E.classOf = c ↔
      Diagram.Represents j₀ bp (x.reindex (rev)) c := by
  have r := (Diagram.related_reindex_iff (rev)).mpr
    (X.presents_diagram.related s (ChargedExtension.Equivalent.refl X))
  change Diagram.classification j₀ bp
    (ChargedExtension.diagramClasses k C e ((ChargedExtension.classesEquiv k G C).symm E.classOf))
      = c ↔ _
  rw [(X.classesEquiv_symm_eq_iff E).mpr h, ChargedExtension.diagramClasses_mk,
    ChargedExtension.classifyingDiagram, (Diagram.classOf_eq_iff _ _ _).mpr r,
    Diagram.classification_eq_iff]

namespace BraidedCrossedExtension
variable (E : BraidedCrossedExtension k G C)

/-- Extract a Picard diagram along the marked equivalence of the neutral component. -/
def diagram : (𝒟).Diagram 𝒥 :=
  (ChargedExtension.exists_extract E).choose.classifyingDiagram e

theorem pointedClassification_eq_iff
    (c : PointedHomotopyClasses (nerveClassifyingSpace H) (PicardModule.space k C)) :
    pointedPicardClassification k C e E.classOf = c ↔ Diagram.Represents j₀ bp (E.diagram e) c :=
  (ChargedExtension.exists_extract E).choose_spec.classification_eq_iff e
    (ChargedExtension.exists_extract E).choose.presents_diagram c

end BraidedCrossedExtension
end

/-- The classification of actual braided crossed extensions over a
fixed braided fusion category, with the same finite group on both sides. -/
def crossedExtensionClassification (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type (u+2)) [Group H] [Finite H]
    (C : Type (u+1)) [Category.{u} C] [BraidedFusionCategory k C] :
    BraidedCrossedExtension.Classes k H C ≃
      PointedHomotopyClasses (nerveClassifyingSpace H) (PicardModule.space k C) :=
  let t : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let : Finite (Shrink.{u} H) := Finite.of_equiv H t.symm.toEquiv
  (BraidedCrossedExtension.reindexEquiv k C t).trans (pointedPicardClassification k C t.symm)

namespace BraidedCrossedExtension
variable [Finite H] (E : BraidedCrossedExtension k H C)

/-- The graded components and their products, transported back to the original group. -/
def extensionDiagram : (𝒟).Diagram 𝒥 :=
  let t : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let : Finite (Shrink.{u} H) := Finite.of_equiv H t.symm.toEquiv
  (E.reindex t).diagram t.symm

def extensionMap : CategoryTheory.nerve 𝒥 ⟶ PicardModule.nerve k C :=
  E.extensionDiagram.toMap

/-- The realized homogeneous map can move to a pointed representative,
tracking the base point by an equivalence with the regular module. -/
def IsClassifyingClass
    (c : PointedHomotopyClasses (nerveClassifyingSpace H) (PicardModule.space k C)) : Prop :=
  Diagram.Represents j₀ bp E.extensionDiagram c

theorem crossedExtensionClassification_eq_iff
    (c : PointedHomotopyClasses (nerveClassifyingSpace H) (PicardModule.space k C)) :
    crossedExtensionClassification k H C E.classOf = c ↔ E.IsClassifyingClass c := by
  let t : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let : Finite (Shrink.{u} H) := Finite.of_equiv H t.symm.toEquiv
  exact (E.reindex t).pointedClassification_eq_iff t.symm c

theorem existsUnique_classifyingClass : ∃! c, E.IsClassifyingClass c := by
  simp only [← crossedExtensionClassification_eq_iff]
  exact ⟨_,rfl,fun _ h => h.symm⟩

/-- Two realizations of the same pointed class are equivalent by an
actual crossed equivalence preserving the neutral marking. -/
theorem isEquivalent_iff_common_class (D : BraidedCrossedExtension k H C) :
    E.IsEquivalent D ↔ ∃ c, E.IsClassifyingClass c ∧ D.IsClassifyingClass c := by
  simp only [← classOf_eq_iff, ← crossedExtensionClassification_eq_iff,
    exists_eq_left', Equiv.apply_eq_iff_eq]
  exact eq_comm

end BraidedCrossedExtension
end CatLib
