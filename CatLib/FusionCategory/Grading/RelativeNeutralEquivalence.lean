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

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C)
    [P.IsMonoidal] (Q : ObjectProperty (RelativeCenter P.ι)) [Q.IsMonoidal]
    (e : ∀ X, Q X ↔ P X.1)

/-- Identify the center of a tensor subcategory with the relative central
objects carried by that subcategory. -/
def supportedInclusion : Center P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (ofSubcategory P) (fun X => (e _).mpr X.1.property)

instance : (supportedInclusion P Q e).Monoidal :=
  monoidalLift Q (ofSubcategory P) (fun X => (e _).mpr X.1.property)

instance : (supportedInclusion P Q e).IsEquivalence := by
  let v := ofSubcategoryFullyFaithful P
  let a : (supportedInclusion P Q e).FullyFaithful := {
    preimage f := v.preimage f.hom
    preimage_map f := v.preimage_map f
    map_preimage f := Q.hom_ext (v.map_preimage _) }
  let := a.full
  let := a.faithful
  let : (supportedInclusion P Q e).EssSurj := ⟨fun Y =>
    ⟨inSubcategory Y.obj ((e _).mp Y.property), ⟨Q.isoMk (Iso.refl _)⟩⟩⟩
  exact {}

/-- Restricting relative crossings to supported objects gives a braiding. -/
@[instance_reducible] def supportedBraiding : BraidedCategory Q.FullSubcategory := by
  let obj (X : Q.FullSubcategory) := inSubcategory X.obj ((e _).mp X.property)
  let m {X Y : Q.FullSubcategory} (f : X ⟶ Y) : obj X ⟶ obj Y :=
    (ofSubcategoryFullyFaithful P).preimage f.hom
  refine {
    braiding := fun X Y => Q.isoMk (crossingSupported X.obj Y.obj ((e _).mp Y.property))
    braiding_naturality_right := fun X {Y Z} f => ?_
    braiding_naturality_left := fun {X Y} f Z => ?_
    hexagon_forward := fun X Y Z => ?_
    hexagon_reverse := fun X Y Z => ?_ }
  · apply Q.hom_ext
    exact congrArg (ofSubcategory P).map (BraidedCategory.braiding_naturality_right (obj X) (m f))
  · apply Q.hom_ext
    exact congrArg (ofSubcategory P).map (BraidedCategory.braiding_naturality_left (m f) (obj Z))
  · apply Q.hom_ext
    exact congrArg (ofSubcategory P).map (BraidedCategory.hexagon_forward (obj X) (obj Y) (obj Z))
  · apply Q.hom_ext
    apply Hom.ext
    let U : P.FullSubcategory := ⟨Z.obj.1, (e _).mp Z.property⟩
    let a := X.obj.1
    let b := Y.obj.1
    let c := P.ι.obj U
    let x := X.obj.2.β U
    let y := Y.obj.2.β U
    change (α_ a b c).inv ≫ (RelativeHalfBraiding.crossProduct x y).hom ≫
        (α_ c a b).inv = a ◁ y.hom ≫ (α_ a c b).inv ≫ x.hom ▷ b
    simp only [a, b, c, RelativeHalfBraiding.crossProduct, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom, whiskerRightIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- The crossed convention reverses the center braiding. -/
@[instance_reducible] def supportedBraided : BraidedCategory Q.FullSubcategory :=
  letI := supportedBraiding P Q e
  reverseBraiding Q.FullSubcategory

/-- The inclusion carries the reversed center braiding to the neutral one. -/
@[instance_reducible] def supportedInclusion_braided :
    letI := supportedBraided P Q e
    letI := reverseBraiding (Center P.FullSubcategory)
    (supportedInclusion P Q e).Braided := by
  have h (X Y : Center P.FullSubcategory) : (ofSubcategory P).mapIso (β_ Y X) =
      crossingSupported ((ofSubcategory P).obj Y) ((ofSubcategory P).obj X) X.1.property :=
    Iso.ext rfl
  letI := supportedBraided P Q e
  letI := reverseBraiding (Center P.FullSubcategory)
  exact {
    toMonoidal := inferInstance
    braided X Y := by
      apply Q.hom_ext
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      erw [Category.id_comp, Category.comp_id]
      exact congrArg Iso.inv (h X Y) }

end CatLib.RelativeCenter

namespace CatLib.FusionGrading
attribute [local instance] relativeFusion relativeFintype

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G) [Fact γ.NeutralNonzero]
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
  RelativeCenter.supportedInclusion (γ.component k C 1) P (γ.relativeGrading_component 1)

instance : γ.relativeNeutral.Monoidal := by unfold relativeNeutral; infer_instance
instance : γ.relativeNeutral.IsEquivalence := by unfold relativeNeutral; infer_instance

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
