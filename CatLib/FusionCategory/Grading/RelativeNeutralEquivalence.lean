/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:12:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralCenterAction
public import CatLib.FusionCategory.Grading.RelativeProducts

/-!
# The neutral component of the crossed relative center

Gelaki–Naidu–Nikshych, Remark 3.8. The neutral component, with
the braiding induced by the crossed structure, is braided tensor
equivalent to the center of the neutral part of the original grading.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CatLib.RelativeCenter

/-- The supported center inclusion is strong monoidal, with identity comparisons. -/
instance ofSubcategoryMonoidal {C : Type*} [Category* C] [MonoidalCategory C]
    (P : ObjectProperty C) [P.IsMonoidal] : (ofSubcategory P).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun X Y => Iso.refl _
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · intro X Y Z f
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · intro X Y Z
    simp only [Iso.refl_hom,id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
    rfl
  · intro X
    simp only [Iso.refl_hom,id_whiskerRight,Category.id_comp]
    rfl
  · intro X
    simp only [Iso.refl_hom,whiskerLeft_id,Category.id_comp]
    rfl

end CatLib.RelativeCenter

namespace CatLib.FusionGrading
attribute [local instance] relativeFusion relativeFintype

variable {k G C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "I" => RelativeCenter.ofSubcategory (γ.component k C 1)
local notation "D" => Center (γ.Component 1)
local notation "N" => γ.relativeGrading.Component 1
local notation "P" => γ.relativeGrading.component k R 1

theorem relativeSupport_eq (g : G) :
    γ.relativeSupport g = γ.relativeGrading.component k R g :=
  funext fun X => propext (γ.relativeGrading_component g X).symm

/-- Inclusion of the center of the neutral subcategory in the neutral piece. -/
def relativeNeutral : D ⥤ N :=
  (P).lift (I) (fun X => (γ.relativeGrading_component _ _).mpr X.1.property)

instance : γ.relativeNeutral.Monoidal :=
  monoidalLift (P) (I) (fun X => (γ.relativeGrading_component _ _).mpr X.1.property)

instance : γ.relativeNeutral.IsEquivalence := by
  let v := RelativeCenter.ofSubcategoryFullyFaithful (γ.component k C 1)
  let a : γ.relativeNeutral.FullyFaithful := {
    preimage f := v.preimage f.hom
    preimage_map f := v.preimage_map f
    map_preimage f := (P).hom_ext (v.map_preimage _) }
  let := a.full
  let := a.faithful
  let : γ.relativeNeutral.EssSurj := ⟨fun Y =>
    ⟨RelativeCenter.inSubcategory Y.obj ((γ.relativeGrading_component _ _).mp Y.property),
      ⟨(P).isoMk (Iso.refl _)⟩⟩⟩
  exact {}

variable (hf : γ.IsFaithful)

/-- The ordinary braiding on the neutral component has the convention of (1). -/
def relativeNeutralEquivalence :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    letI := (γ.relativeCenterCrossing hf).neutralBraided
    letI := reverseBraiding D
    LinearBraidedEquivalence k D N := by
  letI := γ.relativeAction hf
  let s := γ.relativeTranslation hf
  letI := s.tensorAction
  letI := (γ.relativeCenterCrossing hf).neutralBraided
  have e (X Y : D) : (I).map (β_ Y X).inv =
      (s.crossing.neutralIso (γ.relativeNeutral.obj X).property ((I).obj Y)).hom := by
    rw [s.neutral_crossing]
    have q : (I).mapIso (β_ Y X) =
        RelativeCenter.crossingSupported ((I).obj Y) ((I).obj X) X.1.property := Iso.ext rfl
    exact congrArg Iso.inv q
  letI := reverseBraiding D
  letI : γ.relativeNeutral.Braided := {
    toMonoidal := inferInstance
    braided X Y := by
      apply (P).hom_ext
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      erw [Category.id_comp, Category.comp_id]
      exact e X Y }
  exact {
    equiv := γ.relativeNeutral.asEquivalence
    braided := inferInstanceAs γ.relativeNeutral.Braided
    additive := ⟨rfl⟩
    linear := ⟨fun _ _ => rfl⟩ }

end CatLib.FusionGrading
