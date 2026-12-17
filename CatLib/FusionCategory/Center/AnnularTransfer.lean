/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:44:55 +08:00
-/
module

public import CatLib.FusionCategory.Center.MonodromyChannelExpansion
public import CatLib.FusionCategory.Indicators.MonodromyTracePairing

/-! # Annular transfer with a test morphism

Closing the strand `X` in a test `X ⊗ V ⟶ V ⊗ X` acts on
`Hom(B,V)` for every central object `B`. Under induction adjunction
this is postcomposition by a single endomorphism of `I(V)`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Partial pivotal trace over the right-hand factor of a morphism with
possibly distinct source and target on the remaining strand. -/
def pivotalRightClosure (p : PivotalStructure C) {A B X : C} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  (ρ_ A).inv ≫ A ◁ η_ X (Xᘁ) ≫ (α_ A X (Xᘁ : C)).inv ≫ f ▷ (Xᘁ : C) ≫
    (α_ B X (Xᘁ : C)).hom ≫ B ◁ pivotalCap p X ≫ (ρ_ B).hom

theorem pivotalRightClosure_precomp (p : PivotalStructure C) {A B Y X : C}
    (g : A ⟶ B) (f : B ⊗ X ⟶ Y ⊗ X) :
    pivotalRightClosure p (g ▷ X ≫ f) = g ≫ pivotalRightClosure p f := by
  simp only [pivotalRightClosure, comp_whiskerRight, Category.assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc g (η_ X (Xᘁ : C)), associator_inv_naturality_left_assoc]

/-- Transfer of a morphism out of a central object across a test between
the two orders of the ordinary tensor factors. -/
def annularTransfer (p : PivotalStructure C) {V X : C} (K : X ⊗ V ⟶ V ⊗ X)
    (B : Center C) (f : B.1 ⟶ V) : B.1 ⟶ V :=
  pivotalRightClosure p ((B.2.β X).hom ≫ X ◁ f ≫ K)

theorem annularTransfer_precomp (p : PivotalStructure C) {V X : C} (K : X ⊗ V ⟶ V ⊗ X)
    {A B : Center C} (g : A ⟶ B) (f : B.1 ⟶ V) :
    annularTransfer p K A (g.f ≫ f) = g.f ≫ annularTransfer p K B f := by
  dsimp only [annularTransfer]
  rw [← pivotalRightClosure_precomp, ← Category.assoc (g.f ▷ X), g.comm,
    Category.assoc, whiskerLeft_comp, Category.assoc]

section Linear
variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The test transfer on the multiplicity space is linear. -/
def annularTransferLinear (p : PivotalStructure C) {V X : C} (K : X ⊗ V ⟶ V ⊗ X)
    (B : Center C) : Module.End k (B.1 ⟶ V) where
  toFun := annularTransfer p K B
  map_add' f g := by
    simp [annularTransfer, pivotalRightClosure, Preadditive.comp_add, Preadditive.add_comp]
  map_smul' a f := by
    simp [annularTransfer, pivotalRightClosure, Linear.comp_smul, Linear.smul_comp]

end Linear

section Induction
variable (k : Type*) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C]
    [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- The endomorphism of induction representing annular transfer for every
central input. -/
def annularTransferEnd (p : PivotalStructure C) {V X : C} (K : X ⊗ V ⟶ V ⊗ X) :
    centralInductionObj k V ⟶ centralInductionObj k V :=
  let Z := centralInductionObj k V
  centralEndLift k Z.2 (endEvaluation_detects k V) (endCrossing_evaluation k V) Z
    (annularTransfer p K Z (endCounit k V))

theorem annularTransferEnd_counit (p : PivotalStructure C) {V X : C} (K : X ⊗ V ⟶ V ⊗ X) :
    (annularTransferEnd k p K).f ≫ endCounit k V =
      annularTransfer p K (centralInductionObj k V) (endCounit k V) :=
  endLift_counit k _ _

/-- Postcomposition by the induced endomorphism realizes the transfer on
each actual multiplicity space under the induction adjunction. -/
theorem annularTransferEnd_adjunction (p : PivotalStructure C) {V X : C} (K : X ⊗ V ⟶ V ⊗ X)
    (B : Center C) (u : B ⟶ centralInductionObj k V) :
    (u ≫ annularTransferEnd k p K).f ≫ endCounit k V =
      annularTransfer p K B (u.f ≫ endCounit k V) := by
  rw [Center.comp_f, Category.assoc, annularTransferEnd_counit, annularTransfer_precomp]

end Induction
section Spherical
variable [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClass C)]
attribute [local instance] centerRigid

/-- Closing a cut loop against any test is the normalized Markov trace of
the two genuine endomorphisms of induction. -/
theorem induction_loop_annularTransfer_trace (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    [IsFusionCategory ℂ (Center C)] (V X : C) (K : X ⊗ V ⟶ V ⊗ X) (W : Center C) :
    let Z := centralInductionObj ℂ V
    let F := inductionEndEquiv ℂ V V (endCounitSection ℂ V ≫ (monodromyLoop p Z W).f)
    ribbonTrace ℂ r Z (monodromyLoop p Z W ≫ annularTransferEnd ℂ p K) =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) *
      quantumDimension ℂ ((F.app X ≫ K) ≫ p.iso.hom.app (V ⊗ X)) := by
  intro Z F
  rw [ribbonMarkovTrace_all p hs r ht]
  congr 1
  let g := endCounitSection ℂ V ≫ (monodromyLoop p Z W).f
  have ev : (Z.2.β X).hom ≫ X ◁ endCounit ℂ V = (endEvaluation ℂ V).app X :=
    crossing_endCounit ℂ Z.2 (endCrossing_evaluation ℂ V) X
  have unit : endCounitSection ℂ V ≫ (monodromyLoop p Z W ≫ annularTransferEnd ℂ p K).f ≫
      endCounit ℂ V = pivotalPartialRight p (F.app X ≫ K) := by
    change endCounitSection ℂ V ≫ ((monodromyLoop p Z W).f ≫ _) ≫ endCounit ℂ V = _
    rw [Category.assoc, annularTransferEnd_counit]
    change endCounitSection ℂ V ≫ (monodromyLoop p Z W).f ≫
      pivotalRightClosure p ((Z.2.β X).hom ≫ X ◁ endCounit ℂ V ≫ K) = _
    rw [← Category.assoc (endCounitSection ℂ V), ← pivotalRightClosure_precomp,
      ← Category.assoc (Z.2.β X).hom, ev]
    change pivotalRightClosure p (g ▷ X ≫ (endEvaluation ℂ V).app X ≫ K) =
      pivotalRightClosure p ((inductionEndEquiv ℂ V V g).app X ≫ K)
    rw [inductionEndEquiv_app, Category.assoc]
  rw [unit]
  exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
    (trace_partial_right p (F.app X ≫ K)).symm

end Spherical
end CatLib.FusionCenter
