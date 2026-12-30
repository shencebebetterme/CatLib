/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:42:07 +08:00
-/
module

import CatLib.Modular.JointChannels

/-! # Regression tests for labelled transport and the sizes of realizations -/

noncomputable section
namespace CatLib.Tests.MarkingTransport
open CategoryTheory FusionCenter
universe u v u' v' w

variable {I : Type*} {k : Type w} [Field k]

section Ring

-- Different fields and Hom universes. There is no linearity assumption.
variable {l : Type*} [Field l] {A : Type*} [Ring A] {R : BasedRingData I A}
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {B : Type u'} [Category.{v'} B] [FusionCategory l B]

example (E : C ≌ B) [E.functor.Monoidal] (P : Categorification R k C) (x : A) :
    (P.transport (l := l) E).ringEquiv x = GrothendieckRing.map E.functor (P.ringEquiv x) :=
  rfl

example (E : C ≌ B) [E.functor.Monoidal] :
    Nonempty (Categorification R k C) ↔ Nonempty (Categorification R l B) :=
  (Categorification.equivOfEquivalence E).nonempty_congr

end Ring

variable [IsAlgClosed k] [Fintype I]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {B : Type u'} [Category.{v'} B] [BraidedFusionCategory k B]

section Transport
variable (E : C ≌ B) [E.functor.Linear k] [E.functor.Braided]

example {e : I ≃ SimpleClass C} {a : I} {S : Matrix I I k} {t : I → kˣ}
    (h : RibbonMatrixConditions e a S t) :
    RibbonMatrixConditions (e.trans (SimpleClass.equivOfEquivalence E)) a S t :=
  h.transport E

variable [DecidableEq I] {D : ModularDatum k I}

example (Q : D.Categorification C) (f : I ≃ SimpleClass B)
    (h : Q.indices.trans (SimpleClass.equivOfEquivalence E) = f) :
    D.MarkingConditions f :=
  Q.markingConditions_transport E h

example (Q : D.Categorification C) :
    (Q.transport E).ribbon = RibbonStructure.equivOfBraided E Q.ribbon ∧
    (Q.transport E).toCategorification = Q.toCategorification.transport E :=
  ⟨rfl, rfl⟩

example (Q : D.Categorification B) :
    ∃ P : D.Categorification C, P.transport E = Q :=
  (ModularDatum.Categorification.equivOfBraided E).surjective Q

end Transport

variable [DecidableEq I] {D : ModularDatum k I}

-- Even if k and I live higher, the objects can be taken in Type 0.
example (Q : D.Categorification C) :
    ∃ (A : Type) (_ : Category.{w} A) (_ : BraidedFusionCategory k A),
      Nonempty (D.Categorification A) :=
  Q.isRealizable.exists_in_universes

-- A smaller target universe for morphisms needs exactly the field to fit.
example [Small.{v'} k] :
    D.IsRealizable ↔ ∃ (A : Type u') (_ : Category.{v'} A) (_ : BraidedFusionCategory k A),
      Nonempty (D.Categorification A) :=
  D.realizable_iff_exists_in_universes

example (a : I) (S : Matrix I I k) (T : I → k) :
    ModularDatum.JointRealizable a S T ↔ IsUnit S ∧ ∃ (nz : ∀ i, T i ≠ 0)
      (A : Type) (_ : Category.{w} A) (_ : BraidedFusionCategory k A)
      (e : I ≃ SimpleClass A),
      RibbonMatrixConditions e a S (fun i => (Units.mk0 (T i) (nz i))⁻¹) :=
  ModularDatum.jointRealizable_iff_channels_in_universes a S T

end CatLib.Tests.MarkingTransport

#print axioms CatLib.Categorification.equivOfEquivalence
#print axioms CatLib.ModularDatum.Categorification.equivOfBraided
#print axioms CatLib.ModularDatum.MarkingConditions.transport
#print axioms CatLib.ModularDatum.exists_in_universes_iff
#print axioms CatLib.ModularDatum.JointRealizable.exists_in_universes_iff
#print axioms CatLib.ModularDatum.jointRealizable_iff_channels_in_universes
