/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:15:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedDiagram
public import CatLib.FusionCategory.Grading.ChargedClasses
public import CatLib.FusionCategory.Grading.DiagramProductIso
public import CatLib.FusionCategory.Grading.ProductScalar

@[expose] public section

/-!
# Comparing charged diagrams on a prism

A change of balanced triangles that lifts along every edge induces
a charge-preserving comparison, after pulling back the target associator.
The two ends of a prism differ by a scalar tensorator. Its identity
edge functors automatically respect the charges.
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

variable (X Y : ChargedExtension k G C)

/-- Replace only the reassociation, retaining the same central data. -/
def withAssociator (a : X.fixed.2.products.CoherentReassociation) : ChargedExtension k G C :=
  ⟨⟨_, X.fixed.2.products, rfl, a⟩, X.charge, X.positive⟩

theorem withAssociator_eq {a b : X.fixed.2.products.CoherentReassociation}
    (h : CoherentReassociation.classOf a = CoherentReassociation.classOf b) :
    (X.withAssociator a).classOf = (X.withAssociator b).classOf := by
  obtain ⟨q,w⟩ := Quotient.exact h.symm
  refine (classOf_eq_iff _ _).mpr ⟨ProductIso.scalar _ q, ProductIso.scalar_intertwines q b a w,
    (ProductIso.preservesCharge_iff_lifts X.positive X.positive _).mpr ?_⟩
  intro g
  let A := X.positive.presentation g
  change A.Lifts A (𝟙 _)
  refine ⟨𝟙 _, ?_⟩
  rw [Category.id_comp, (toBrauerPicard k C).map_id]
  exact (Category.comp_id _).symm

/-- Identify an endpoint using the pullback of its reassociation. -/
theorem pull_class {y : (𝒟).Diagram 𝒥} (v : Y.Presents y)
    (w : BrauerPicard.Comparison X.fixed.diagram.val.toDiagramFrame (forgetDiagram y))
    (l : ∀ g, (X.positive.presentation g).Lifts (y.obj (edge g)).presentation
      (BrauerPicard.ofEquivalence (w.J (edge g)))) :
    ∃ a : X.fixed.2.products.CoherentReassociation,
      w.pull = a.diagram ∧ (X.withAssociator a).classOf = Y.classOf := by
  obtain ⟨z,hz,d⟩ := v
  let m := w.trans z.symm
  have r : m.pull = w.pull := w.trans_pull z.symm (z.symm_pull hz)
  have hm (g : G) : (X.positive.presentation g).Lifts (Y.positive.presentation g)
      (BrauerPicard.ofEquivalence (m.J (edge g))) := by
    have q := (l g).comp (d g).symm
    rw [← BrauerPicard.ofEquivalence_symm] at q
    exact q
  obtain ⟨j,hj⟩ := ProductIso.diagramComparison_surjective X.fixed.2.associator
    Y.fixed.2.associator m
  rw [← hj] at r hm
  refine ⟨j.pullCoherent Y.fixed.2.associator, r.symm.trans (j.diagramComparison_pull _ _), ?_⟩
  exact (classOf_eq_iff _ _).mpr ⟨j,j.intertwines_pull _,
    (j.preservesCharge_iff_lifts X.positive Y.positive).mpr hm⟩

end CatLib.FusionGrading.ChargedExtension
