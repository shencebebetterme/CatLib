/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:05:05 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralComparison
public import CatLib.FusionCategory.Grading.CentralPullback
public import CatLib.FusionCategory.Grading.FixedExtension

/-! # Extracting homogeneous central markings from crossed extensions

Start with the fixed-base realization of a marked grading. Full
faithfulness pulls its neutral crossings back to the homogeneous
objects, retaining the entire marking isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionGrading Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u

section
variable {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]

/-- A homogeneous realization with a central structure matching the
given marking, for any centrally marked grading. -/
theorem FusionGrading.MarkedModel.exists_central_marking (M : MarkedModel k G B)
    (c : ∀ W, HalfBraiding (M.marking.functor.obj W))
    (q : IsCentralMarking M.marking.functor c) :
    ∃ Y : FixedExtension k G B, ∃ b : ∀ W, HalfBraiding (Y.2.neutralFunctor.obj W),
      IsCentralMarking Y.2.neutralFunctor b ∧
      ∃ r : Y.2.system.Realization M.model.grading,
        PreservesHalfBraiding.Over r.functor Y.2.neutralFunctor M.marking.functor b c := by
  obtain ⟨Y,h⟩ := FixedExtension.exists_extract M
  obtain ⟨e,i,hi⟩ := (MarkedModel.classOf_eq_iff _ _).mp h
  let r := Y.2.system.restrict M.model.grading e
  have w : MonoidallyIsomorphic (Y.2.neutralFunctor ⋙ r.functor) M.marking.functor :=
    (Y.neutral.symm.whiskerRight (Y.markedData.data.system.inclusion ⋙ e.equiv.functor)).trans
      ((MonoidallyIsomorphic.assoc Y.markedData.neutral Y.markedData.data.system.inclusion
        e.equiv.functor).symm.trans ⟨i,hi⟩)
  obtain ⟨j,hj⟩ := w
  let := r.ff.full
  let := r.ff.faithful
  obtain ⟨b,t⟩ := PreservesHalfBraiding.exists_pull j c
  exact ⟨Y,b,t.reflect_marking q,r,j,hj,t⟩

end

namespace BraidedCrossedExtension

section
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
    {B : Type*} [Category* B] [BraidedFusionCategory k B] (X : BraidedCrossedExtension k G B)

theorem inclusion_image (W : X.total.carrier) :
    X.inclusion.essImage W ↔ X.total.grading.component k X.total.carrier 1 W := by
  let := X.total.crossing.neutralBraided
  let P := X.total.grading.component k X.total.carrier 1
  change (X.marking.equiv.functor ⋙ P.ι).essImage W ↔ P W
  rw [Functor.essImage_comp_of_essSurj]
  constructor
  · rintro ⟨Y,⟨i⟩⟩
    exact P.prop_of_iso i Y.property
  · intro h
    exact ⟨⟨W,h⟩,⟨Iso.refl _⟩⟩

/-- The marked base maps braidedly into the center of the total category. -/
theorem markedHalf_central : IsCentralMarking X.inclusion X.markedHalf := by
  let := X.total.crossing.neutralBraided
  let P := X.marking.equiv.functor
  have w (U V : B) : μ X.inclusion U V = (μ P U V).hom := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  have h := X.total.crossing.neutral_central
  constructor
  · intro U V g m
    exact h.1 (P.map g) m
  · intro U V m
    rw [w,← h.2 (P.obj U) (P.obj V)]
    exact h.1 (μ P U V) m
  · intro U V
    rw [w,w]
    exact congrArg (fun f => f.hom) (Functor.LaxBraided.braided (F:=P) U V)

end

variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B] (X : BraidedCrossedExtension k G B)

/-- The original grading and its prescribed neutral inclusion. -/
def markedModel : MarkedModel k G B where
  model := X.total.grading.model X.faithful
  marking := {
    functor := X.inclusion
    additive := inferInstanceAs X.inclusion.Additive
    linear := inferInstanceAs (X.inclusion.Linear k)
    monoidal := inferInstanceAs X.inclusion.Monoidal
    full := inferInstanceAs X.inclusion.Full
    faithful := inferInstanceAs X.inclusion.Faithful
    image := X.inclusion_image }

theorem exists_central_marking [Finite G] :
    ∃ Y : FixedExtension k G B, ∃ b : ∀ W, HalfBraiding (Y.2.neutralFunctor.obj W),
      IsCentralMarking Y.2.neutralFunctor b ∧
      ∃ r : Y.2.system.Realization X.total.grading,
        PreservesHalfBraiding.Over r.functor Y.2.neutralFunctor X.inclusion b X.markedHalf :=
  X.markedModel.exists_central_marking X.markedHalf X.markedHalf_central

end BraidedCrossedExtension
end CatLib
