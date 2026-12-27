/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:11:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PositiveTriangle
public import CatLib.FusionCategory.Grading.DiagramExtension
public import CatLib.FusionCategory.Morita.PicardDiagramChange
public import CatLib.FusionCategory.Morita.BrauerPicardPasting

@[expose] public section

/-!
# Picard diagrams presenting charged extensions

The regular neutral component and the positive module of the unit need
only be equivalent. We record comparisons of the balanced triangles
and demand compatibility both with the charges and with reassociation.
-/

noncomputable section

namespace CatLib.FusionGrading.ChargedExtension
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
open PicardMultiplication BrauerPicard.RegularDiagram
open CategoricalGroup.Pentagon
variable {G : Type u} [Group G]
local notation "𝒟" => PicardModule.pentagon k C
local notation "ℬ" => BrauerPicard.pentagon k C
local notation "𝒥" => SingleObj Gᵐᵒᵖ
local notation "⋆" => SingleObj.star Gᵐᵒᵖ

/-- The given diagram has the correct charged sectors, product and
reassociation, up to a change of bimodule representatives. -/
def Presents (X : ChargedExtension k G C) (x : (𝒟).Diagram 𝒥) : Prop :=
  ∃ z : BrauerPicard.Comparison X.fixed.diagram.val.toDiagramFrame (forgetDiagram x),
    z.pull = X.fixed.diagram.val ∧
    ∀ g, (X.positive.presentation g).Lifts (x.obj (edge g)).presentation
      (BrauerPicard.ofEquivalence (z.J (edge g)))

section
variable (X : ChargedExtension k G C)
local notation "S" g:max => NeutralCharge.Positive.picard X.charge X.positive g
local notation "K" g:max => X.positive.equivalence g

/-- The positive left modules and their balanced pairings. -/
def frame : DiagramFrame (PicardModule.products k C) 𝒥 where
  obj f := S (degree f)
  comp p := (X.positive.exists_positive_triangle (degree_comp p)).choose

/-- Change back from the positive models to the original sectors. -/
def comparison :
    BrauerPicard.Comparison (forgetFrame X.frame) X.fixed.diagram.val where
  J f := (K (degree f)).symm
  change p :=
    let t := (X.positive.exists_positive_triangle (degree_comp p)).choose_spec.symm
    ⟨t.choose, t.choose_spec⟩

def diagram : (𝒟).Diagram 𝒥 := pullDiagram X.comparison

theorem presents_diagram : X.Presents X.diagram := by
  let a : BrauerPicard.Comparison (forgetDiagram X.diagram).toDiagramFrame X.fixed.diagram.val :=
    X.comparison
  refine ⟨a.symm, a.symm_pull rfl, ?_⟩
  intro g
  change (X.positive.presentation g).Lifts (S g).presentation
    (BrauerPicard.ofEquivalence (M := X.fixed.2.products.component g)
      (N := (S g).positiveBimodule) (K g).symm.symm)
  rw [BrauerPicard.ofEquivalence_symm, BrauerPicard.ofEquivalence_symm, IsIso.inv_inv]
  exact (X.positive.presentation g).lifts_identify

end

end CatLib.FusionGrading.ChargedExtension
