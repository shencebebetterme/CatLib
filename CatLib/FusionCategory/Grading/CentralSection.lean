/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:23:59 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralCenterAction
public import CatLib.CategoryTheory.Monoidal.RelativeCenterSection
public import CatLib.TensorCategory.Crossed.Restriction

/-! # Translation preserves the section of a central grading

The relative half-braidings specified by a central lift of the neutral
component are characterized by the cancellation of two crossings. One
comes from the relative action, the other from the ambient center.
Translation preserves both crossings with their comparison maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading.RelativeTranslation
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
attribute [local instance] relativeFusion relativeFintype

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [CharZero k] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
    (s : RelativeTranslation γ hf)
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
local notation "T" g:max => act R g
local notation "e" => RelativeCenter.exchange (ObjectProperty.ι (γ.component k C 1))

variable (b : ∀ W : γ.Component 1, HalfBraiding W.obj)

/-- On the section, the two crossings with a central neutral object cancel. -/
theorem oppositeSection_iff (X : R) :
    letI := s.tensorAction
    RelativeCenter.oppositeSection b X ↔
    ∀ W : γ.Component 1, let V : Center C := ⟨W.obj,b W⟩
      let h := (γ.relativeGrading_component 1 ((J).obj V)).mpr W.property
      (s.crossing.neutralIso h X).hom ≫ (e X V).hom = 𝟙 _ := by
  let := s.tensorAction
  constructor
  · intro h W
    dsimp only
    rw [s.neutral_crossing]
    apply RelativeCenter.Hom.ext
    change (X.2.β W).inv ≫ ((b W).β X.1).inv = 𝟙 _
    rw [← h W,Iso.inv_hom_id]
  · intro h W
    have r := h W
    dsimp only at r
    rw [s.neutral_crossing] at r
    have q := congrArg RelativeCenter.Hom.f r
    change (X.2.β W).inv ≫ ((b W).β X.1).inv = 𝟙 _ at q
    rw [Iso.inv_comp_eq,Category.comp_id] at q
    exact q.symm

include s in
/-- The action on the full relative center preserves the image of the
opposite section. -/
theorem oppositeSection_stable : TranslationStable G (RelativeCenter.oppositeSection b) := by
  let := s.tensorAction
  let : Finite G := Finite.of_surjective γ.degree hf
  intro g X x
  rw [s.oppositeSection_iff] at x ⊢
  intro W
  let V : Center C := ⟨W.obj,b W⟩
  let h := (γ.relativeGrading_component 1 ((J).obj V)).mpr W.property
  let u := s.u g V
  dsimp only
  apply (cancel_epi (u.hom ▷ (T g).obj X)).mp
  rw [s.crossing.neutralIso_left_assoc (s.crossing.translate_neutral g h) h u.hom,
    Category.comp_id,← s.exchange_translate,← Category.assoc,
    ← s.crossing.neutral_translate g h X,Category.assoc,← CategoryTheory.Functor.map_comp_assoc]
  have a : (s.crossing.neutralIso h X).hom ≫ (e X V).hom = 𝟙 _ := x W
  rw [a,CategoryTheory.Functor.map_id,Category.id_comp,μ_δ_assoc]

end CatLib.FusionGrading.RelativeTranslation
