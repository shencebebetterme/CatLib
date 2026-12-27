/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:13:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterInsertion
public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor
public import CatLib.FusionCategory.Grading.CrossedMarking

/-! # The marked sector cover of a central grading

The inverse to forgetting the opposite half-braiding is strict on the
underlying objects and maps. Thus it preserves the specified central
family of the homogeneous system, including its individual braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory RelativeCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C K D : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    [Category.{u} K] [MonoidalCategory K] [Category.{u} D] [FusionCategory k D]
    [Fintype (SimpleClass D)] (Z : C ⥤ Center K) [Z.Braided]
local notation "F" => Z ⋙ Center.forget K

namespace HomogeneousSystem
variable [Preadditive K] [Linear k K] [MonoidalPreadditive K] [MonoidalLinear k K]
    [Finite G] (S : HomogeneousSystem k G K)
local notation "V" => (F) ⋙ HomogeneousSystem.inclusion S

theorem canonical_cover : S.grading.SectorCover S.degree S.inclusion where
  mul := S.mul
  support := S.component
  cover {g _} hm := S.exists_singleton g hm

theorem canonical_marking [(V).Full]
    (image : ∀ X, (V).essImage X ↔ S.grading.component k S.Total 1 X) :
    ∃ v : S.grading.NeutralCrossing, ∀ Y X (p : S.grading.component k S.Total 1 ((V).obj Y)),
      ((v.half ⟨_,p⟩).β ((V).obj X)).hom =
        (ChargeSquare.map S.inclusion ((Z.obj Y).2.β ((F).obj X))).hom := by
  let : S.canonical.tags.IsEquivalence := S.canonical.tagEquivalence.isEquivalence_functor
  let T := Z ⋙ FusionCenter.mapEquivalence S.canonical.tags
  let W := T ⋙ Center.forget S.grading.Homogeneous ⋙ S.grading.homogeneousInclusion
  let : W.Full := inferInstanceAs (V).Full
  obtain ⟨v,h⟩ := S.grading.compatible_neutralCrossing T image
  refine ⟨v,?_⟩
  intro Y X p
  have r := h Y p (S.canonical.tags.obj ((F).obj X))
  refine r.trans ?_
  change S.grading.homogeneousInclusion.map
    ((((FusionCenter.mapEquivalence S.canonical.tags).obj (Z.obj Y)).2.β
      (S.canonical.tags.obj ((F).obj X))).hom) = _
  rw [FusionCenter.mapEquivalence_crossing]
  rfl

end HomogeneousSystem

namespace FusionGrading
variable (γ : FusionGrading k D G) (v : γ.NeutralCrossing)
local notation "P₀" => γ.component k D 1
local notation "A" => ObjectProperty.FullSubcategory (oppositeSection (P := P₀) v.half)
local notation "U" => sectionForget (P := P₀) v.half
local notation "δ₀" => γ.sectionGrading (b := v.half)
variable [AdmitsFusion k (oppositeSection (P := γ.component k D 1) v.half).FullSubcategory]
    [RigidCategory (oppositeSection (P := γ.component k D 1) v.half).FullSubcategory]
    [Fintype (SimpleClass (oppositeSection (P := γ.component k D 1) v.half).FullSubcategory)]
local instance : FusionCategory k A := AdmitsFusion.withDuals k A

variable {I : K ⥤ D} [I.Monoidal] {d : K → G}
local notation "J" => I ⋙ IsCentralInclusion.insert (NeutralCrossing.central v)

omit [I.Monoidal] in
theorem section_cover (c : γ.SectorCover d I) : (δ₀).SectorCover d (J) where
  mul := c.mul
  support m := (γ.sectionGrading_component _ _).mpr (c.support m)
  cover {g m} p := by
    obtain ⟨x,hx,⟨e⟩⟩ := c.cover ((γ.sectionGrading_component g m).mp p)
    exact ⟨x,hx,⟨oppositeSectionIso e⟩⟩

variable [CharZero k] (hf : γ.IsFaithful)
attribute [local instance] relativeFusion relativeFintype

omit [BraidedFusionCategory k C] [Z.Braided] in
theorem section_marking (image : ∀ X, ((F) ⋙ I).essImage X ↔ (P₀) X)
    (good : ∀ Y X (p : (P₀) (((F) ⋙ I).obj Y)),
      ((v.half ⟨_,p⟩).β (((F) ⋙ I).obj X)).hom =
        (ChargeSquare.map I ((Z.obj Y).2.β ((F).obj X))).hom) :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    let t := (γ.relativeTranslation hf).oppositeSection_stable v.half
    letI := t.action
    letI := t.tensorAction k
    SectorCover.Marking (γ.sectionCrossing (b := v.half) hf) (I := J) Z := by
  let := γ.relativeAction hf
  let s := γ.relativeTranslation hf
  let := s.tensorAction
  let t := s.oppositeSection_stable v.half
  let := t.action
  let := t.tensorAction k
  constructor
  · intro X
    rw [γ.sectionGrading_component,← image]
    constructor
    · rintro ⟨Y,⟨e⟩⟩
      exact ⟨Y,⟨(U).mapIso e⟩⟩
    · rintro ⟨Y,⟨e⟩⟩
      exact ⟨Y,⟨oppositeSectionIso e⟩⟩
  · intro Y X p
    let M := (J).obj ((F).obj Y)
    let N := (J).obj ((F).obj X)
    apply (U).map_injective
    have hM := (γ.relativeGrading_component 1 M.obj).mpr
      ((γ.sectionGrading_component _ _).mp p)
    have e := congrArg RelativeCenter.Hom.f (s.neutral_crossing hM N.obj)
    let Q : γ.Component 1 := ⟨_,(γ.sectionGrading_component _ _).mp p⟩
    have r : N.obj.2.β Q = ((v.half Q).β N.obj.1).symm := Iso.ext (N.property Q)
    refine e.trans ((congrArg Iso.inv r).trans ((good Y X Q.property).trans ?_))
    change _ = ((𝟙 _ ≫ μ I _ _) ≫ I.map _ ≫ δ I _ _ ≫ 𝟙 _)
    rw [Category.id_comp,Category.comp_id]
    rfl

end FusionGrading
end CatLib
