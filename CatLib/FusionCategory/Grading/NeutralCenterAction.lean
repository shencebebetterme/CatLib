/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:42:42 +08:00
-/
module

public import CatLib.FusionCategory.Center.SupportedAction
public import CatLib.FusionCategory.Grading.RelativeBraiding
public import CatLib.FusionCategory.Grading.NeutralAction

/-!
# The action of a graded extension on the center of its neutral component

Gelaki–Naidu–Nikshych, Remark 3.4. The action restricts coherently to
the center of the neutral component. On this component the neutral
crossing is the reverse of the braiding in Mathlib's center.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
open CategoricalGroupAction Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace RelativeTranslation
variable (s : RelativeTranslation γ hf)
local notation "T" g:max => act R g
local notation "E" => EquivariantObject G R
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))
local notation "b" => RelativeCenter.exchange (ObjectProperty.ι (γ.component k C 1))
variable {g h : G} {X Y Z X' Y' : RelativeCenter (γ.component k C 1).ι}
    {V W : Center C}

attribute [local instance] relativeFusion relativeFintype
local notation "D" => Center (γ.Component 1)
local notation "I" => RelativeCenter.ofSubcategory (γ.component k C 1)

include s in
theorem stable : RelativeCenter.Stable (γ.component k C 1) G := by
  intro g X
  simpa using s.translate g (Y := (I).obj X) X.1.property

theorem neutral_crossing (hx : γ.relativeGrading.component k R 1 X) (Y : R) :
    letI := s.tensorAction
    (s.crossing.neutralIso hx Y).hom =
      (RelativeCenter.crossingSupported Y X ((γ.relativeGrading_component _ _).mp hx)).inv := by
  let := s.tensorAction
  let a := (γ.relativeGrading_component _ _).mp hx
  rw [CrossedBraiding.neutralIso, CrossedBraiding.withIso_hom]
  apply (cancel_epi (s.cross a Y).inv).mp
  change (s.cross a Y).inv ≫ (s.cross a Y).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]
  apply RelativeCenter.Hom.ext
  change ((oneIso G R).hom.app Y).f ▷ X.1 =
    (s.test a Y).hom ≫ (Y.2.β ⟨X.1,a⟩).inv
  rw [s.test_neutral, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option maxHeartbeats 600000 in
theorem center_braided :
    letI := s.tensorAction
    letI := s.stable.action
    letI := s.stable.tensorAction k
    letI := reverseBraiding D
    IsBraidedGroupAction G D := by
  let := s.tensorAction
  let := s.stable.action
  let := s.stable.tensorAction k
  have e (A B : R) (a : (P) A.1) (b' : (P) B.1) :
      (RelativeCenter.crossingSupported A B b').inv =
        (I).map (β_ (RelativeCenter.inSubcategory A a) (RelativeCenter.inSubcategory B b')).inv := by
    have p : RelativeCenter.crossingSupported A B b' =
        (I).mapIso (β_ (RelativeCenter.inSubcategory A a) (RelativeCenter.inSubcategory B b')) :=
      Iso.ext rfl
    exact congrArg Iso.inv p
  let := reverseBraiding D
  let : Finite G := Finite.of_surjective γ.degree hf
  constructor
  intro g X Y
  apply (I).map_injective
  have h := s.crossing.neutral_translate g
    ((γ.relativeGrading_component 1 ((I).obj X)).mpr X.1.property) ((I).obj Y)
  rw [s.neutral_crossing, s.neutral_crossing] at h
  rw [e _ _ Y.1.property, e _ _ (s.stable g Y)] at h
  exact h

end RelativeTranslation

variable (γ) (hf : γ.IsFaithful)
local notation "D" => Center (γ.Component 1)

/-- Translation on the ordinary center of the neutral component. -/
@[instance_reducible] def gradedCenterAction : CategoricalGroupAction G D := by
  letI := γ.relativeAction hf
  exact (γ.relativeTranslation hf).stable.action

/-- The translated functors and their coherence maps preserve the tensor product. -/
@[instance_reducible] def gradedCenterTensorAction :
    letI := γ.gradedCenterAction hf
    TensorGroupAction k G D := by
  letI := γ.relativeAction hf
  letI := (γ.relativeTranslation hf).tensorAction
  exact (γ.relativeTranslation hf).stable.tensorAction k

omit [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
/-- Remark 3.4, with the paper's braiding convention. -/
theorem gradedCenterAction_braided :
    letI := γ.gradedCenterAction hf
    letI := γ.gradedCenterTensorAction hf
    letI := reverseBraiding D
    IsBraidedGroupAction G D := by
  let := γ.relativeAction hf
  exact (γ.relativeTranslation hf).center_braided

end CatLib.FusionGrading
