/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:16:26 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SectionMarking
public import CatLib.FusionCategory.Grading.BalancedClassification

/-! # Realizing a specified lift from a central family on the sectors -/

@[expose] public section
noncomputable section
namespace CatLib.HomogeneousSystem
open CategoryTheory MonoidalCategory RelativeCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {C K : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    [Category.{u} K] [MonoidalCategory K]
    [Preadditive K] [Linear k K] [MonoidalPreadditive K] [MonoidalLinear k K]
    (S : HomogeneousSystem k G K)
    (Z : C ⥤ Center K) [Z.Braided] (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal]
local notation "F" => Z ⋙ Center.forget K
local notation "V" => (F) ⋙ HomogeneousSystem.inclusion S

/-- Use the actual crossings to mark a faithful crossed extension. The
underlying graded category is the completion of the specified system. -/
theorem exists_lifted [(V).Full] [(V).Faithful] [(V).Additive] [(V).Linear k]
    (image : ∀ X, (V).essImage X ↔ S.grading.component k S.Total 1 X)
    (passage : ∀ {D : Type (u+1)} [Category.{u} D] [FusionCategory k D] [Fintype (SimpleClass D)]
      [CategoricalGroupAction G D] [TensorGroupAction k G D] {γ : FusionGrading k D G}
      (B : CrossedBraiding γ) (I : K ⥤ D) [I.Monoidal] (c : γ.SectorCover S.degree I),
      FusionGrading.SectorCover.Marking B (I := I) Z → Nonempty (c.Crossing B (F) L)) :
    ∃ E : LiftedExtension L, Nonempty (E.extension.total.grading.GradedEquivalence S.grading) := by
  obtain ⟨v,good⟩ := S.canonical_marking Z image
  let γ := S.grading
  let hf := S.faithful
  let P := γ.component k S.Total 1
  let D := (oppositeSection (P := P) v.half).FullSubcategory
  let U := sectionForget (P := P) v.half
  let h := v.central
  let d := h.admitsFusion (k := k)
  let := d.rigid.some
  let := AdmitsFusion.withDuals k D
  let := SimpleClass.fintype k D
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  let t := (γ.relativeTranslation hf).oppositeSection_stable v.half
  let := t.action
  let := t.tensorAction k
  let δ := γ.sectionGrading (b := v.half)
  let B := γ.sectionCrossing (b := v.half) hf
  let I := S.inclusion ⋙ h.insert
  have c : δ.SectorCover S.degree I := γ.section_cover v S.canonical_cover
  have r : FusionGrading.SectorCover.Marking B (I := I) Z :=
    γ.section_marking Z v hf image good
  let : ((F) ⋙ I).Full := inferInstanceAs ((V) ⋙ h.insert).Full
  let : ((F) ⋙ I).Faithful := inferInstanceAs ((V) ⋙ h.insert).Faithful
  let : ((F) ⋙ I).Additive := inferInstanceAs ((V) ⋙ h.insert).Additive
  let : ((F) ⋙ I).Linear k := inferInstanceAs (((V) ⋙ h.insert).Linear k)
  obtain ⟨q⟩ := passage B I c r
  obtain ⟨E,e⟩ := B.exists_lifted (γ.sectionGrading_faithful h hf)
    ((F) ⋙ I) r.image r.braided q.liftCrossing
  refine ⟨E,?_⟩
  rw [e]
  let := h.isEquivalence
  exact ⟨{
    equiv := U.asEquivalence
    additive := inferInstanceAs U.Additive
    linear := inferInstanceAs (U.Linear k)
    monoidal := inferInstanceAs U.Monoidal
    preserves := fun g X => (γ.sectionGrading_component g X).mp }⟩

end CatLib.HomogeneousSystem
