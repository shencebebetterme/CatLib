/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:13:51 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedDiagram
public import CatLib.FusionCategory.Grading.DiagramProductIso
public import CatLib.FusionCategory.Morita.PicardInterpolation

@[expose] public section

/-!
# Charge-preserving equivalences give pointed homotopies

Paste the two presentations to a comparison of extensions and lift
its sides before interpolating between the resulting Picard diagrams.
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

theorem Presents.related {X Y : ChargedExtension k G C} {x y : (𝒟).Diagram 𝒥}
    (u : X.Presents x) (v : Y.Presents y) (w : X.Equivalent Y) :
    Diagram.Related ⋆ x y := by
  obtain ⟨a,ha,la⟩ := u
  obtain ⟨b,hb,lb⟩ := v
  obtain ⟨j,h,t⟩ := w
  let m := j.diagramComparison X.fixed.2.associator Y.fixed.2.associator
  have hm : m.pull = X.fixed.diagram.val := by
    exact j.pull_eq_of_intertwines _ _ h
  let s := a.symm.trans m
  apply related_of_comparison ⋆ (s.trans b)
  · rw [s.trans_pull b hb]
    exact (a.symm.trans_pull m hm).trans (a.symm_pull ha)
  · intro i l f
    have r := (j.preservesCharge_iff_lifts X.positive Y.positive).mp t (degree f)
    have q := ((la (degree f)).symm.comp r).comp (lb (degree f))
    rw [← BrauerPicard.ofEquivalence_symm] at q
    exact q

end CatLib.FusionGrading.ChargedExtension
