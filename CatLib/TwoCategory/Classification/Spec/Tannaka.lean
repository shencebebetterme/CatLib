/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Tannaka duality over a free model of the spectrum.
-/
public import CatLib.TwoCategory.Classification.Spec.ContractibleSlices
public import CatLib.TwoCategory.Classification.Spec.FreeModel
public import CatLib.TwoCategory.Classification.Spec.Reconstruction

@[expose] public section
open CatLib
/-!
# Tannaka duality over a free model of the spectrum

A symmetric multifusion category over an algebraically closed field of characteristic zero is the
category of representations of a free model of its spectrum in super vector spaces.

## Main definitions

* `CatLib.HigherCategory.MultifusionClassification.FreeModel.evaluation`: the values of an object.
* `CatLib.HigherCategory.MultifusionClassification.FreeModel.IsRepresentation`: representations.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.FreeModel.full_faithful_evaluation`
* `CatLib.HigherCategory.MultifusionClassification.FreeModel.exists_evaluation_iso`
-/

universe u

open CategoryTheory MonoidalCategory CatLib.TwoCategory CatLib.TensorCategory

namespace CatLib.HigherCategory.MultifusionClassification.FreeModel

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E)

/-- The values of an object at the points of a model of the spectrum. -/
def evaluation : E ⥤ P.Obj ⥤ (VecG.superVec k) where
  obj e :=
    { obj := fun p => (P.fiber.obj p).functor.obj e
      map := fun f => (P.fiber.map f).iso.hom.app e
      map_id := fun p => by rw [P.fiber.map_id]; rfl
      map_comp := fun f g => by rw [P.fiber.map_comp]; rfl }
  map u :=
    { app := fun p => (P.fiber.obj p).functor.map u
      naturality := fun _ _ f => ((P.fiber.map f).iso.hom.naturality u).symm }

/-- A functor from a model of the spectrum to super vector spaces is a *representation* if its
morphisms are isomorphisms and the parity acts by the parity of super vector spaces. -/
structure IsRepresentation (V : P.Obj ⥤ (VecG.superVec k)) : Prop where
  /-- The morphisms act by isomorphisms. -/
  isIso {p q : P.Obj} (f : p ⟶ q) : IsIso (V.map f)
  /-- The parity acts by the parity. -/
  map_parity (p : P.Obj) :
    V.map (P.parity.app p) = (CatLib.TwoCategory.parity k).toIdInvolution.app (V.obj p)

variable [AdmitsMultifusion k E] [IsAlgClosed k] [CharZero k]

/-- **Tannaka duality**, first half: natural transformations between the values come from unique
morphisms. -/
theorem full_faithful_evaluation : P.evaluation.Full ∧ P.evaluation.Faithful := by
  refine ⟨⟨fun {X Y} φ => ?_⟩, ⟨fun {X Y f g} h => eq_of_forall_map_eq (k := k) fun t => ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := exists_whiskerLeft_eq_of_contracts P.contracts (A := specValue k X)
      (B := specValue k Y) φ
    obtain ⟨f, hf⟩ := exists_map_eq_app ψ
    exact ⟨f, NatTrans.ext (funext fun p => (hf _).trans (congr($(hψ).app p)))⟩
  · have := (P.contracts t).isConnected
    obtain ⟨x⟩ : Nonempty (CostructuredArrow P.fiber t) := inferInstance
    rw [← cancel_epi (x.hom.iso.hom.app X), ← x.hom.iso.hom.naturality,
      ← x.hom.iso.hom.naturality]
    exact congrArg (· ≫ _) congr($(h).app x.left)

/-- **Tannaka duality**, second half: every representation is the values of an object. -/
theorem exists_evaluation_iso {V : P.Obj ⥤ (VecG.superVec k)} (hV : P.IsRepresentation V) :
    ∃ e : E, Nonempty (P.evaluation.obj e ≅ V) := by
  obtain ⟨W, ⟨i⟩⟩ := exists_iso_comp_of_contracts P.contracts V hV.isIso
  obtain ⟨X, ⟨j⟩⟩ := exists_specValue_iso W fun t => by
    have := (P.contracts t).isConnected
    obtain ⟨x⟩ : Nonempty (CostructuredArrow P.fiber t) := inferInstance
    rw [← cancel_epi (W.map x.hom), ← W.map_comp, SuperFiberFunctor.parityAction.naturality,
      W.map_comp, (CatLib.TwoCategory.parity k).toIdInvolution.naturality, ← P.fiber_parity]
    refine congrArg (· ≫ W.map x.hom) ((cancel_epi (i.hom.app x.left)).1 ?_)
    refine (i.hom.naturality (P.parity.app x.left)).symm.trans ?_
    rw [hV.map_parity]
    exact ((CatLib.TwoCategory.parity k).toIdInvolution.naturality (i.hom.app x.left)).symm
  exact ⟨X, ⟨Functor.isoWhiskerLeft P.fiber j ≪≫ i.symm⟩⟩

end CatLib.HigherCategory.MultifusionClassification.FreeModel
