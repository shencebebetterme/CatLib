/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:25:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSection
public import CatLib.TensorCategory.Equivalence.Tensor
public import CatLib.TensorCategory.Crossed.Neutral
public import CatLib.TensorCategory.BraidedAutoequivalence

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

set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

namespace RelativeCenter.IsCentralInclusion
variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal]
    {b : ∀ W : P.FullSubcategory, HalfBraiding W.obj} (h : IsCentralInclusion b)

/-- A central inclusion determines a braiding on its source. -/
@[instance_reducible] def braided : BraidedCategory P.FullSubcategory where
  braiding X Y := P.isoMk ((b X).β Y.obj)
  braiding_naturality_right X _ _ f := P.hom_ext ((b X).naturality f.hom)
  braiding_naturality_left f Z := P.hom_ext (h.1 f Z.obj)
  hexagon_forward X Y Z := by
    apply P.hom_ext
    change (α_ X.obj Y.obj Z.obj).hom ≫ ((b X).β (Y.obj ⊗ Z.obj)).hom ≫ (α_ Y.obj Z.obj X.obj).hom = _
    have e := (b X).monoidal Y.obj Z.obj
    rw [e]
    simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  hexagon_reverse X Y Z := by
    apply P.hom_ext
    change (α_ X.obj Y.obj Z.obj).inv ≫ ((b (X ⊗ Y)).β Z.obj).hom ≫ (α_ Z.obj X.obj Y.obj).inv = _
    have e := h.2 X Y Z.obj
    rw [e]
    simp only [RelativeHalfBraiding.crossProduct,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
      whiskerRightIso_hom,Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id]
    rfl

end RelativeCenter.IsCentralInclusion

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

local notation "L" => γ.sectionGrading (b := b)
local notation "P" => γ.component k C 1
local notation "I" => ObjectProperty.ι (component k D (γ.sectionGrading (b := b)) 1)

def sectionNeutral : (L).Component 1 ⥤ γ.Component 1 :=
  (P).lift ((I) ⋙ (U)) (fun X => (γ.sectionGrading_component _ _).mp X.property)

instance : (γ.sectionNeutral (b := b)).Monoidal :=
  monoidalLift (P) ((I) ⋙ (U)) (fun X => (γ.sectionGrading_component _ _).mp X.property)

include h in
theorem sectionNeutral_isEquivalence : (γ.sectionNeutral (b := b)).IsEquivalence := by
  let := h.isEquivalence
  refine { full := by unfold sectionNeutral; infer_instance
           faithful := by unfold sectionNeutral; infer_instance
           essSurj := ⟨fun X => ?_⟩ }
  let e := (U).objObjPreimageIso X.obj
  exact ⟨⟨(U).objPreimage X.obj, (γ.sectionGrading_component _ _).mpr
    ((P).prop_of_iso e.symm X.property)⟩,⟨(P).isoMk e⟩⟩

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

/-- Forgetting the opposite half-braiding identifies the two neutral braidings. -/
def sectionNeutralEquivalence :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    let t := (γ.relativeTranslation hf).oppositeSection_stable b
    letI := t.action
    letI := t.tensorAction k
    letI := (γ.sectionCrossing (b := b) hf).neutralBraided
    letI := h.braided
    LinearBraidedEquivalence k ((L).Component 1) (γ.Component 1) := by
  letI := γ.relativeAction hf
  let s := γ.relativeTranslation hf
  letI := s.tensorAction
  let t := s.oppositeSection_stable b
  letI := t.action
  letI := t.tensorAction k
  letI := (γ.sectionCrossing (b := b) hf).neutralBraided
  letI := h.braided
  let F := γ.sectionNeutral (b := b)
  let := γ.sectionNeutral_isEquivalence h
  letI : F.Braided := {
    toMonoidal := inferInstanceAs (γ.sectionNeutral (b := b)).Monoidal
    braided X Y := by
      apply (P).hom_ext
      change ((𝟙 ((F.obj X).obj ⊗ (F.obj Y).obj) ≫ 𝟙 _) ≫ 𝟙 _) ≫ (F.map (β_ X Y).hom).hom =
        ((b (F.obj X)).β (F.obj Y).obj).hom ≫ ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _)
      simp only [Category.id_comp,Category.comp_id]
      have hx := (γ.relativeGrading_component 1 X.obj.obj).mpr
        ((γ.sectionGrading_component _ _).mp X.property)
      have e := congrArg RelativeCenter.Hom.f (s.neutral_crossing hx Y.obj.obj)
      have r : Y.obj.obj.2.β (F.obj X) = ((b (F.obj X)).β Y.obj.obj.1).symm :=
        Iso.ext (Y.obj.property (F.obj X))
      exact e.trans (congrArg Iso.inv r) }
  exact {
    equiv := F.asEquivalence
    braided := inferInstanceAs F.Braided
    additive := ⟨rfl⟩
    linear := ⟨fun _ _ => rfl⟩ }

end

/-- A faithful grading with a central neutral component admits a braided
crossed realization, up to graded tensor equivalence. -/
theorem exists_marked_crossed_of_central [CharZero k] (hf : γ.IsFaithful)
    (h : IsCentralInclusion (P := γ.component k C 1) b) :
    ∃ (_ : AdmitsFusion k D) (_ : RigidCategory D),
      letI := AdmitsFusion.withDuals k D
      ∃ (_ : Fintype (SimpleClass D))
      (δ : FusionGrading k D G) (_ : CategoricalGroupAction G D) (_ : TensorGroupAction k G D),
      δ.IsFaithful ∧ (∃ B : CrossedBraiding δ,
        letI := B.neutralBraided
        letI := h.braided
        Nonempty (LinearBraidedEquivalence k (δ.Component 1) (γ.Component 1))) ∧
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
    t.action,t.tensorAction k,γ.sectionGrading_faithful h hf,
    ⟨γ.sectionCrossing hf, ⟨γ.sectionNeutralEquivalence h hf⟩⟩,
    ⟨inferInstance⟩,inferInstance,h.isEquivalence,fun g X => γ.sectionGrading_component g X⟩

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
  obtain ⟨a,r,t,δ,u,m,f,⟨B,_⟩,s⟩ := γ.exists_marked_crossed_of_central hf h
  exact ⟨a,r,t,δ,u,m,f,⟨B⟩,s⟩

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
