/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:10:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCentralBraiding
public import CatLib.FusionCategory.Grading.PicardCentralUnit
public import CatLib.FusionCategory.Grading.TaggedBraiding

/-! # A braided marking for the neutral Picard sector

Evaluation at the unit identifies the underlying functor of the central
translation with the ordinary regular orbit. This is fully faithful and
exhausts the neutral component after additive completion.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CompatibleReassociation
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k] [Finite G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
    {P : PicardMultiplication k G C} {a : P.Reassociation}
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction) (b : P.NeutralCharge)
local notation "K" => corrected h j

local notation "V₀" => (centerFunctor h j b ⋙ Center.forget (K)) ⋙ HomogeneousSystem.inclusion (system h j)

omit [BraidedCategory C] in
/-- The specified central functor itself identifies the neutral component. -/
theorem centerFunctor_image :
    (V₀).Full ∧ (V₀).Faithful ∧ (V₀).Additive ∧ (V₀).Linear k ∧
      ∀ X, (V₀).essImage X ↔ (h.system j).grading.component k _ 1 X := by
  let S := h.system j
  let W : P.Homogeneous := 𝟙_ K
  have d : W.degree = 1 := (h.neutralTensor j).neutral _
  let := h.orbit j W.obj d (Iso.refl _)
  let : (actionRight C W.obj).Linear k := ((P.piece W.degree).leftAt W.obj).2
  let : (actionRight C W.obj).Additive := Functor.additive_of_preserves_binary_products _
  let O : C ⥤ (K) := actionRight C W.obj ⋙ P.tag W.degree
  let : O.Full := inferInstanceAs (actionRight C W.obj ⋙ P.tag W.degree).Full
  let : O.Faithful := inferInstanceAs (actionRight C W.obj ⋙ P.tag W.degree).Faithful
  let : O.Additive := inferInstanceAs (actionRight C W.obj ⋙ P.tag W.degree).Additive
  let : O.Linear k := inferInstanceAs ((actionRight C W.obj ⋙ P.tag W.degree).Linear k)
  let R := O ⋙ S.inclusion
  let V := V₀
  let e : V ≅ R := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (h.actionFunctor j b)
    (BimoduleFunctor.centerEvaluation (K))) S.inclusion
  let := Functor.Full.of_iso e.symm
  let := Functor.Faithful.of_iso e.symm
  let := Functor.additive_of_iso e.symm
  let := Functor.linear_of_iso k e.symm
  refine ⟨inferInstanceAs V.Full,inferInstanceAs V.Faithful,inferInstanceAs V.Additive,
    inferInstanceAs (V.Linear k),?_⟩
  intro X
  constructor
  · rintro ⟨Y,⟨f⟩⟩
    apply (S.grading.component k S.Total 1).prop_of_iso ((e.app Y).symm ≪≫ f)
    have t := S.component ((P.tag W.degree).obj (Y ⊙ₗ W.obj))
    change S.grading.component k S.Total W.degree (R.obj Y) at t
    rwa [d] at t
  · intro q
    obtain ⟨Y,t,⟨f⟩⟩ := S.exists_singleton 1 q
    obtain ⟨Z,⟨i⟩⟩ := value_cover W.obj Y (t.trans d.symm)
    exact ⟨Z,⟨e.app Z ≪≫ S.inclusion.mapIso i ≪≫ f⟩⟩

theorem marked_neutralCrossing (hb : b.Positive) :
    ∃ v : (h.system j).grading.NeutralCrossing, letI := v.central.braided
      Nonempty (LinearBraidedEquivalence k C ((h.system j).grading.Component 1)) := by
  let S := h.system j
  obtain ⟨f,g,d,l,image⟩ := h.centerFunctor_image j b
  let := h.centerBraided j b hb
  let : S.canonical.tags.IsEquivalence := S.canonical.tagEquivalence.isEquivalence_functor
  let T := h.centerFunctor j b ⋙ FusionCenter.mapEquivalence S.canonical.tags
  let V := T ⋙ Center.forget S.grading.Homogeneous ⋙ S.grading.homogeneousInclusion
  let : V.Full := f
  let : V.Faithful := g
  let : V.Additive := d
  let : V.Linear k := l
  exact S.grading.marked_neutralCrossing T image

end CatLib.PicardMultiplication.CompatibleReassociation
