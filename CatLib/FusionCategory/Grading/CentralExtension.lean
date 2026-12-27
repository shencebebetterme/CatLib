/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:25:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSection
public import CatLib.TensorCategory.Equivalence.Tensor
public import CatLib.TensorCategory.Crossed.Neutral

/-! # A braided crossed category for a central grading

A compatible half-braiding of the neutral component with the ambient
category determines a full tensor subcategory of the relative center.
The forgetful functor is a graded tensor equivalence to the original
category. Translation on the relative center preserves this subcategory,
so it restricts with its crossed braiding and all its coherence maps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction CatLib.TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 400000

namespace RelativeCenter.IsCentralInclusion
variable {k C : Type*} [Field k] [Category* C] [FusionCategory k C]
    {P : ObjectProperty C} [P.IsMonoidal]
    {b : ∀ W : P.FullSubcategory, HalfBraiding W.obj}
    (h : IsCentralInclusion b)
local notation "D" => ObjectProperty.FullSubcategory (oppositeSection b)
local notation "U" => sectionForget b

include h in
/-- The full section is a fusion category, with the inherited tensor product. -/
theorem admitsFusion : AdmitsFusion k D := by
  let := h.isEquivalence
  let := AdmitsFusion.ofExisting k C
  have e : IsTensorEquivalent k D C := (isTensorEquivalent_iff _ _ _).mpr
    ⟨(U).asEquivalence,inferInstanceAs (U).Monoidal,inferInstanceAs (U).Additive,
      inferInstanceAs ((U).Linear k)⟩
  exact e.symm.isFusion

end RelativeCenter.IsCentralInclusion

namespace FusionGrading
open RelativeCenter
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    {b : ∀ W : γ.Component 1, HalfBraiding W.obj}
    (h : IsCentralInclusion (P := γ.component k C 1) b)
local notation "D" => ObjectProperty.FullSubcategory (oppositeSection (P := γ.component k C 1) b)
local notation "U" => sectionForget (P := γ.component k C 1) b

theorem sectionLiftsDegrees : γ.LiftsDegrees (U) := fun _ _ => (U).map_surjective _

section
variable [AdmitsFusion k (oppositeSection (P := γ.component k C 1) b).FullSubcategory]
    [RigidCategory (oppositeSection (P := γ.component k C 1) b).FullSubcategory]
    [Fintype (SimpleClass (oppositeSection (P := γ.component k C 1) b).FullSubcategory)]
local instance : FusionCategory k D := AdmitsFusion.withDuals k D

/-- The section carries the original grading. -/
def sectionGrading : FusionGrading k D G := (γ.sectionLiftsDegrees (b := b)).grading

theorem sectionGrading_component (g : G) (X : D) :
    (γ.sectionGrading (b := b)).component k D g X ↔ γ.component k C g X.obj.1 :=
  (γ.sectionLiftsDegrees (b := b)).component g X

include h in
theorem sectionGrading_faithful (hf : γ.IsFaithful) : (γ.sectionGrading (b := b)).IsFaithful := by
  let := h.isEquivalence
  apply (γ.sectionLiftsDegrees (b := b)).faithful _ hf
  intro X
  exact ⟨(U).objPreimage X,X,((U).objObjPreimageIso X).inv,𝟙 _,inferInstance,inferInstance⟩

variable [CharZero k] (hf : γ.IsFaithful)
attribute [local instance] relativeFusion relativeFintype

/-- The restriction of the relative crossed braiding to the section. -/
def sectionCrossing :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    let t := (γ.relativeTranslation hf).oppositeSection_stable b
    letI := t.action
    letI := t.tensorAction k
    CrossedBraiding (γ.sectionGrading (b := b)) := by
  letI := γ.relativeAction hf
  letI := (γ.relativeTranslation hf).tensorAction
  let t := (γ.relativeTranslation hf).oppositeSection_stable b
  exact (γ.relativeCenterCrossing hf).restrict t (γ.sectionGrading (b := b))
    (fun g X => (γ.sectionGrading_component g X).trans (γ.relativeGrading_component g X.obj).symm)

end

/-- A faithful grading with a central neutral component admits a braided
crossed realization, up to graded tensor equivalence. -/
theorem exists_crossed_of_central [CharZero k] (hf : γ.IsFaithful)
    (h : IsCentralInclusion (P := γ.component k C 1) b) :
    ∃ (_ : AdmitsFusion k D) (_ : RigidCategory D),
      letI := AdmitsFusion.withDuals k D
      ∃ (_ : Fintype (SimpleClass D))
      (δ : FusionGrading k D G) (_ : CategoricalGroupAction G D) (_ : TensorGroupAction k G D),
      δ.IsFaithful ∧ Nonempty (CrossedBraiding δ) ∧
        Nonempty (U).Monoidal ∧ (U).Linear k ∧ (U).IsEquivalence ∧
        (∀ g X, δ.component k D g X ↔ γ.component k C g ((U).obj X)) := by
  let hD := h.admitsFusion (k := k)
  let := hD.rigid.some
  let := AdmitsFusion.withDuals k D
  let := SimpleClass.fintype k D
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  let t := (γ.relativeTranslation hf).oppositeSection_stable b
  exact ⟨hD,hD.rigid.some,inferInstance,γ.sectionGrading (b := b),
    t.action,t.tensorAction k,γ.sectionGrading_faithful h hf,⟨γ.sectionCrossing hf⟩,
    ⟨inferInstance⟩,inferInstance,h.isEquivalence,fun g X => γ.sectionGrading_component g X⟩

end FusionGrading
namespace CrossedBraiding
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)

/-- The ordinary half-braiding of a neutral object on the whole extension. -/
def neutralHalf (X : γ.Component 1) : HalfBraiding X.obj where
  β := B.neutralIso X.property
  naturality f := B.neutralIso_right X.property f
  monoidal Y Z := by
    apply (cancel_epi (α_ X.obj Y Z).hom).mp
    apply (cancel_mono (α_ Y Z X.obj).hom).mp
    simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]
    exact B.neutralIso_forward X.property Y Z

theorem neutral_central : RelativeCenter.IsCentralInclusion (P := γ.component k C 1) B.neutralHalf := by
  refine ⟨fun {_ _} f X => B.neutralIso_left _ _ f.hom X,?_⟩
  intro V W X
  apply (cancel_epi (α_ V.obj W.obj X).inv).mp
  apply (cancel_mono (α_ X V.obj W.obj).inv).mp
  simp only [RelativeHalfBraiding.crossProduct,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id]
  exact B.neutralIso_reverse V.property W.property X

end CrossedBraiding
end CatLib
