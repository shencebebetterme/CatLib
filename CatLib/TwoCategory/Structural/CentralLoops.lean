/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:41:12 +08:00
-/
module

public import CatLib.QuantumTopology.MultifusionTwo
public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import CatLib.CategoryTheory.Abelian.Subquotients
import CatLib.TwoCategory.Classification.Centre.Dominant

/-! # Central loops detect the Müger centre

In a multifusion Gray monoid every transparent loop of the tensor unit
is a retract of a central loop. This part of the classification also
works with different universes for the field and the 2-category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.IsMultifusion
open CategoryTheory Bicategory CatLib.TwoCategory MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u w

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{u,u} B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B} (h : IsMultifusion k G)

local instance : BraidedCategory (EndMonoidal G.unit) := G.braided

/-- Central endomorphisms with their exchange data. -/
abbrev CentralLoop := h.grayCat.CentralEnd

/-- Evaluation at the tensor unit, retaining CatLib's category of loops. -/
abbrev loopEval : h.CentralLoop ⥤ EndMonoidal G.unit :=
  LinearGrayCat.CentralEnd.eval (D := h.grayCat) 0

theorem loopCenter :
    CatLib.TensorCategory.mugerCenter (h.grayCat.EndUnit 0) =
      braidedCentralizer (⊤ : ObjectProperty (EndMonoidal G.unit)) :=
  congrArg (fun b : BraidedCategory (EndMonoidal G.unit) =>
    @CatLib.TensorCategory.mugerCenter _ _ _ b) h.endUnitBraided

theorem centralizes_eval (z : h.CentralLoop) (Y : EndMonoidal G.unit) :
    Centralizes (h.loopEval.obj z) Y := by
  have hz := z.mugerCenter_app 0
  rw [h.loopCenter] at hz
  exact hz Y trivial

/-- The central restriction to the actual Müger centre of the loop category. -/
def centerEval : h.CentralLoop ⥤ MugerCenter (EndMonoidal G.unit) :=
  (braidedCentralizer ⊤).lift h.loopEval (fun z Y _ => h.centralizes_eval z Y)

theorem centerEval_faithful : h.centerEval.Faithful := by
  refine ⟨fun {z z'} f g e => LinearGrayCat.CentralEnd.Hom.ext (funext fun i => ?_)⟩
  obtain rfl := Subsingleton.elim i 0
  exact congrArg (fun t => t.hom) e

variable [IsAlgClosed k]

/-- The support argument for central extensions supplies a split inclusion,
with no assumption that the transparent loop is simple. -/
theorem transparent_iff_retract (X : EndMonoidal G.unit) :
    (∀ Y, Centralizes X Y) ↔ ∃ z : h.CentralLoop, Nonempty (Retract X (h.loopEval.obj z)) := by
  constructor
  · intro hx
    have mem : CatLib.TensorCategory.mugerCenter (h.grayCat.EndUnit 0) X := by
      rw [h.loopCenter]
      exact fun Y _ => hx Y
    obtain ⟨z, i, p, hip⟩ :=
      CatLib.HigherCategory.MultifusionClassification.exists_retract_of_mugerCenter
        (D := h.grayCat) (l := 0) (fun a b => by
          obtain rfl := Subsingleton.elim a 0
          obtain rfl := Subsingleton.elim b 0
          exact h.multifusion.isFiniteSemisimpleTwoCategory)
        h.multifusion.hasDuals mem
    exact ⟨z, ⟨⟨i, p, hip⟩⟩⟩
  · rintro ⟨z, ⟨r⟩⟩ Y
    let T := MonoidalCategory.tensorLeft Y
    have : IsSplitMono (MonoidalCategoryStruct.whiskerLeft Y r.i) :=
      IsSplitMono.mk' ⟨T.map r.r, show T.map r.i ≫ T.map r.r = 𝟙 _ by
        rw [← T.map_comp, r.retract, T.map_id]⟩
    exact ((h.centralizes_eval z Y).symm.of_mono_right r.i).symm

theorem centerEval_retracts (X : MugerCenter (EndMonoidal G.unit)) :
    ∃ z : h.CentralLoop, Nonempty (Retract X (h.centerEval.obj z)) := by
  obtain ⟨z, ⟨r⟩⟩ := (h.transparent_iff_retract X.obj).mp (fun Y => X.property Y trivial)
  exact ⟨z, ⟨⟨ObjectProperty.homMk r.i, ObjectProperty.homMk r.r, by ext; exact r.retract⟩⟩⟩

theorem centerEval_dominant : CatLib.IsDominant h.centerEval := by
  intro X
  obtain ⟨z, ⟨r⟩⟩ := h.centerEval_retracts X
  have : IsSplitMono r.i := IsSplitMono.mk' ⟨r.r, r.retract⟩
  exact ⟨z, X, r.i, 𝟙 _, inferInstance, inferInstance⟩

end CatLib.TwoCategory.Gray.IsMultifusion
