/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:56:01 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedExtensionClasses
public import CatLib.TensorCategory.Crossed.GaugingReindex

/-! # Reindexing marked braided crossed extensions

Restriction changes the action and the degrees. On the neutral component
its unit comparison cancels the relabelling of degree one, so the original
marking gives a braided marking of the reindexed category.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory CategoricalGroupAction CrossedBraiding
open Functor.LaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

universe v w u
variable {k : Type u} [Field k] [IsAlgClosed k] {G H : Type*} [Group G] [Group H]

namespace Gauging.Crossed

variable (X : Gauging.Crossed.{v,w} k G) (e : H ≃* G)


theorem reindex_neutral (Y : X.carrier) :
    (X.reindex e).grading.component k _ 1 Y ↔ X.grading.component k _ 1 Y := by
  change (X.grading.reindex e).component k _ 1 Y ↔ _
  rw [FusionGrading.reindex_component,map_one]

private theorem eval_eq {D : Type*} [Category* D] {F K L : D ⥤ D} (p : F = K)
    (i : K ≅ L) (Y : D) :
    (eqToIso p ≪≫ i).app Y = eqToIso (congrArg (fun T => T.obj Y) p) ≪≫ i.app Y := by
  subst K
  simp

theorem reindex_neutralIso {Y : X.carrier} (h : X.grading.component k _ 1 Y) (Z : X.carrier) :
    (X.reindex e).crossing.neutralIso ((X.reindex_neutral e Y).mpr h) Z =
      X.crossing.neutralIso h Z := by
  let p := (X.grading.reindex_component e 1 Y).mp ((X.reindex_neutral e Y).mpr h)
  let := restrict e.toMonoidHom X.carrier
  change X.crossing.withIso p ((oneIso H X.carrier).app Z) = _
  rw [restrict_oneIso, eval_eq]
  exact X.crossing.withIso_reindex e.map_one p _

/-- The identity on underlying neutral objects is braided. -/
def reindexNeutral :
    letI := X.crossing.neutralBraided
    letI := (X.reindex e).crossing.neutralBraided
    LinearBraidedEquivalence k (X.grading.Component 1) ((X.reindex e).grading.Component 1) := by
  letI := X.crossing.neutralBraided
  letI := (X.reindex e).crossing.neutralBraided
  let h : X.grading.component k _ 1 ≤ (X.grading.reindex e).component k X.carrier 1 :=
    fun Y => (X.reindex_neutral e Y).mpr
  let F : X.grading.Component 1 ⥤ (X.reindex e).grading.Component 1 := ObjectProperty.ιOfLE h
  let : F.IsEquivalence := {
    full := inferInstanceAs (ObjectProperty.ιOfLE h).Full
    faithful := inferInstanceAs (ObjectProperty.ιOfLE h).Faithful
    essSurj := ⟨fun Y => ⟨⟨Y.obj,(X.reindex_neutral e Y.obj).mp Y.property⟩,⟨Iso.refl _⟩⟩⟩ }
  let mon : F.Monoidal := inferInstanceAs (ObjectProperty.ιOfLE h).Monoidal
  let br : F.Braided := { mon with
    braided := by
      intro Y Z
      change 𝟙 _ ≫ F.map (β_ Y Z).hom = (β_ (F.obj Y) (F.obj Z)).hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact ObjectProperty.hom_ext _ (congrArg Iso.hom (X.reindex_neutralIso e Y.property Z.obj).symm) }
  exact { equiv := F.asEquivalence, braided := br, additive := ⟨rfl⟩, linear := ⟨fun _ _ => rfl⟩ }

end Gauging.Crossed

namespace BraidedCrossedExtension
variable {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (X Y : BraidedCrossedExtension k G C) (e : H ≃* G)

/-- Reindex both the crossed category and its neutral marking. -/
def reindex : BraidedCrossedExtension k H C where
  total := X.total.reindex e
  faithful := (X.total.grading.reindex_faithful_iff e).mpr X.faithful
  marking := by
    letI := X.total.crossing.neutralBraided
    letI := (X.total.reindex e).crossing.neutralBraided
    exact X.marking.trans (X.total.reindexNeutral e)

/-- Forgetting the new degree does not change the neutral inclusion. -/
def reindexInclusionIso : (X.reindex e).inclusion ≅ X.inclusion := Iso.refl _

instance : (X.reindexInclusionIso e).hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ 𝟙 _ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp
    rfl
  tensor A B := by
    change (𝟙 _ ≫ 𝟙 _ ≫ _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ _
    simp
    rfl

theorem reindex_inclusion : MonoidallyIsomorphic (X.reindex e).inclusion X.inclusion :=
  ⟨X.reindexInclusionIso e,inferInstance⟩

theorem isEquivalent_reindex_iff :
    (X.reindex e).IsEquivalent (Y.reindex e) ↔ X.IsEquivalent Y := by
  constructor
  · rintro ⟨J,i⟩
    let : J.equiv.toFunctor.Monoidal := J.monoidal
    refine ⟨CrossedEquivalence.ofReindex e J,?_⟩
    exact (((X.reindex_inclusion e).symm.whiskerRight J.equiv.toFunctor).trans i).trans
      (Y.reindex_inclusion e)
  · rintro ⟨J,i⟩
    let : J.equiv.toFunctor.Monoidal := J.monoidal
    exact ⟨J.reindex e,(((X.reindex_inclusion e).whiskerRight J.equiv.toFunctor).trans i).trans
      (Y.reindex_inclusion e).symm⟩

/-- The crossed comparison for the round trip respects the original marking. -/
theorem isEquivalent_reindex_symm : X.IsEquivalent ((X.reindex e).reindex e.symm) :=
  ⟨X.total.reindexSymm e,(MonoidallyIsomorphic.rightUnitor X.inclusion).trans
    (((X.reindex e).reindex_inclusion e.symm).trans (X.reindex_inclusion e)).symm⟩

variable [Finite G] [Finite H]

@[simp] theorem reindex_classOf_iff :
    (X.reindex e).classOf = (Y.reindex e).classOf ↔ X.classOf = Y.classOf := by
  rw [classOf_eq_iff, classOf_eq_iff, isEquivalent_reindex_iff]

omit [Finite H] in
@[simp] theorem reindex_symm_classOf :
    ((X.reindex e).reindex e.symm).classOf = X.classOf :=
  (classOf_eq_iff.mpr (X.isEquivalent_reindex_symm e)).symm

variable (k C) in
/-- Equivalence classes of marked braided crossed extensions are independent
of the universe chosen for the finite group. -/
def reindexEquiv : Classes k G C ≃ Classes k H C where
  toFun := Quotient.lift (fun X => (X.reindex e).classOf)
    (fun X Y h => (X.reindex_classOf_iff Y e).mpr (Quotient.sound h))
  invFun := Quotient.lift (fun X => (X.reindex e.symm).classOf)
    (fun X Y h => (X.reindex_classOf_iff Y e.symm).mpr (Quotient.sound h))
  left_inv x := Quotient.inductionOn x fun X => X.reindex_symm_classOf e
  right_inv x := Quotient.inductionOn x fun X => X.reindex_symm_classOf e.symm

@[simp] theorem reindexEquiv_apply :
    reindexEquiv k C e X.classOf = (X.reindex e).classOf := rfl

end BraidedCrossedExtension
end CatLib
