/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:25:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTests
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-!
# Extending equivariant relative half-braidings to all objects

Use the equivariance in degree `g` to untwist the crossing of a
homogeneous test. The simple crossings extend naturally. The formula
against an arbitrary map to a restricted central object characterizes
them without reference to a decomposition.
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
    {hf : γ.IsFaithful} [CharZero k] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
open CategoricalGroupAction Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace RelativeTranslation
variable (s : RelativeTranslation γ hf)
local notation "T" g:max => act R g
local notation "E" => EquivariantObject G R
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))

variable (Y : EquivariantObject G (RelativeCenter (γ.component k C 1).ι))
    {Z : Center C} {X X' : C} {g : G}

/-- On a test in degree `g` apply the inverse equivariance first. -/
def untwist (h : γ.component k C g X) : Y.obj.1 ⊗ X ≅ X ⊗ Y.obj.1 :=
  whiskerRightIso ((U).mapIso (Y.u g).symm) X ≪≫ s.test h Y.obj

@[reassoc] theorem untwist_natural (hx : γ.component k C g X) (hx' : γ.component k C g X')
    (f : X ⟶ X') :
    Y.obj.1 ◁ f ≫ (s.untwist Y hx').hom = (s.untwist Y hx).hom ≫ f ▷ Y.obj.1 := by
  change _ ≫ (Y.u g).inv.f ▷ X' ≫ _ = ((Y.u g).inv.f ▷ X ≫ _) ≫ _
  rw [whisker_exchange_assoc, s.test_left hx hx', Category.assoc]

/-- Extend from simple tests to arbitrary tests by naturality. -/
def extension : tensorLeft Y.obj.1 ≅ tensorRight Y.obj.1 :=
  Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (tensorLeft Y.obj.1) (tensorRight Y.obj.1)
    (fun i => s.untwist Y ((γ.component_simple_rep _ i).mpr rfl))

theorem extension_rep (i : SimpleClass C) :
    (s.extension Y).hom.app i.rep = (s.untwist Y ((γ.component_simple_rep _ i).mpr rfl)).hom :=
  Semisimple.isoOfSimpleComponents_hom_app k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (tensorLeft Y.obj.1) (tensorRight Y.obj.1)
    (fun i => s.untwist Y ((γ.component_simple_rep _ i).mpr rfl)) i

@[reassoc] theorem extension_naturality (f : X ⟶ X') :
    Y.obj.1 ◁ f ≫ (s.extension Y).hom.app X' = (s.extension Y).hom.app X ≫ f ▷ Y.obj.1 :=
  (s.extension Y).hom.naturality f

theorem extension_homogeneous (hx : γ.component k C g X) :
    (s.extension Y).hom.app X = (s.untwist Y hx).hom := by
  apply Semisimple.map_ext_simple (tensorLeft Y.obj.1) (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  by_cases hf : f = 0
  · simp [hf]
  have h := hx i ⟨f,hf⟩
  subst g
  change Y.obj.1 ◁ f ≫ _ = Y.obj.1 ◁ f ≫ _
  rw [s.extension_naturality, s.extension_rep, s.untwist_natural Y ((γ.component_simple_rep _ i).mpr rfl) hx]

/-- Translation of a map into an equivariant generator. -/
def translated (g : G) (i : Y.obj ⟶ (J).obj Z) : Y.obj ⟶ (J).obj Z :=
  (Y.u g).inv ≫ (T g).map i ≫ (s.u g Z).hom

omit [CharZero k] in
theorem translated_mul (g h : G) (i : Y.obj ⟶ (J).obj Z) :
    s.translated Y g (s.translated Y h i) = s.translated Y (g*h) i := by
  apply (cancel_epi ((T g).map (Y.u h).hom ≫ (Y.u g).hom)).mp
  unfold translated
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc,
    Y.mul, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc, ← s.mul]
  exact (mulIso R g h).hom.naturality_assoc i _

@[reassoc] theorem extension_map (hx : γ.component k C g X) (i : Y.obj ⟶ (J).obj Z) :
    (s.extension Y).hom.app X ≫ X ◁ i.f =
      (s.translated Y g i).f ▷ X ≫ (Z.2.β X).hom := by
  rw [s.extension_homogeneous Y hx]
  change ((Y.u g).inv.f ▷ X ≫ (s.test hx Y.obj).hom) ≫ _ = _
  rw [Category.assoc, s.test_inclusion, ← comp_whiskerRight_assoc]
  rfl

/-- No change on restriction to the neutral component. -/
theorem extension_neutral (hx : (P) X) :
    (s.extension Y).hom.app X = (Y.obj.2.β ⟨X,hx⟩).hom := by
  rw [s.extension_homogeneous Y hx]
  change (Y.u (1 : G)).inv.f ▷ X ≫ (s.test hx Y.obj).hom = _
  rw [s.test_neutral, ← Y.u_one, ← comp_whiskerRight_assoc]
  have eq : (Y.u 1).inv.f ≫ (Y.u 1).hom.f = 𝟙 _ := congrArg RelativeCenter.Hom.f (Y.u 1).inv_hom_id
  rw [eq, id_whiskerRight, Category.id_comp]


open RelativeHalfBraiding

/-- Two successive tests multiply the translation of the inclusion
in an ordinary central object. -/
theorem extension_tensor {h : G} (hx : γ.component k C g X) (hx' : γ.component k C h X') :
    (s.extension Y).hom.app (X ⊗ X') =
      (crossTests ((s.extension Y).app X) ((s.extension Y).app X')).hom := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts Y.obj
  apply (cancel_mono ((r.map ((U) ⋙ tensorLeft (X ⊗ X'))).i)).mp
  change _ ≫ (X ⊗ X') ◁ r.i.f = _ ≫ (X ⊗ X') ◁ r.i.f
  rw [s.extension_map Y (γ.tensor_support hx hx') r.i, Z.2.monoidal]
  simp only [crossTests, Iso.app_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  erw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, s.extension_map Y hx' r.i,
    whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, s.extension_map Y hx (s.translated Y h r.i),
    s.translated_mul, comp_whiskerRight ((s.translated Y (g*h) r.i).f ▷ X), Category.assoc, ← associator_inv_naturality_left_assoc]
  rfl


/-- The ordinary central object attached to an equivariant relative object. -/
def centralObject : Center C := ⟨Y.obj.1, {
  β := (s.extension Y).app
  naturality f := s.extension_naturality Y f
  monoidal A B := by
    let v := s.extension Y
    change v.hom.app (A ⊗ B) = (crossTests (v.app A) (v.app B)).hom
    apply Semisimple.map_ext_simple (tensorRight B ⋙ tensorLeft Y.obj.1)
      (IsMultifusionCategory.semisimple (k := k) A)
    intro i f
    apply Semisimple.map_ext_simple (tensorLeft i.rep ⋙ tensorLeft Y.obj.1)
      (IsMultifusionCategory.semisimple (k := k) B)
    intro j p
    change Y.obj.1 ◁ (i.rep ◁ p) ≫ Y.obj.1 ◁ (f ▷ B) ≫ _ =
      Y.obj.1 ◁ (i.rep ◁ p) ≫ Y.obj.1 ◁ (f ▷ B) ≫ _
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← MonoidalCategory.tensorHom_def']
    exact (s.extension_naturality Y (f ⊗ₘ p)).trans
      (((congrArg (· ≫ (f ⊗ₘ p) ▷ Y.obj.1) (s.extension_tensor Y
        ((γ.component_simple_rep _ i).mpr rfl) ((γ.component_simple_rep _ j).mpr rfl)))).trans
        (RelativeCenter.crossTests_natural v.app (fun q => v.hom.naturality q) f p).symm)
}⟩


/-- Forgetting the extended half-braiding away from the neutral component
recovers the original relative object, by the identity on carriers. -/
def restrictCentral : Y.obj ≅ (J).obj (s.centralObject Y) :=
  RelativeCenter.isoMk (Iso.refl _) fun X => by
    change 𝟙 Y.obj.1 ▷ X.obj ≫ (s.extension Y).hom.app X.obj =
      (Y.obj.2.β X).hom ≫ X.obj ◁ 𝟙 Y.obj.1
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
      s.extension_neutral Y X.property]

theorem translated_restrictCentral (g : G) :
    s.translated Y g (Z := s.centralObject Y) (s.restrictCentral Y).hom = (s.restrictCentral Y).hom := by
  apply RelativeCenter.Hom.ext
  apply γ.cancel_component hf g
  intro X hx
  apply (cancel_mono ((s.centralObject Y).2.β X).hom).mp
  rw [← s.extension_map Y hx (s.restrictCentral Y).hom]
  change (s.extension Y).hom.app X ≫ X ◁ 𝟙 Y.obj.1 =
    𝟙 Y.obj.1 ▷ X ≫ (s.extension Y).hom.app X
  erw [whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.id_comp]

/-- The isomorphism is equivariant. Faithfulness of the grading is used
to detect the equivariance equation in each degree. -/
def comparisonIso : Y ≅ s.comparison.obj (s.centralObject Y) :=
  EquivariantObject.isoMk (s.restrictCentral Y) (fun g => by
    rw [← Iso.eq_inv_comp]
    exact (s.translated_restrictCentral Y g).symm)

instance : s.comparison.EssSurj :=
  ⟨fun Y => ⟨s.centralObject Y,⟨(s.comparisonIso Y).symm⟩⟩⟩

instance : s.comparison.IsEquivalence where

end RelativeTranslation
end CatLib.FusionGrading
