/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:52:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.BraidedCrossedExtension

/-! # Classes of marked braided crossed extensions

A crossed equivalence must carry the given marking to the other one by a
monoidal natural isomorphism. The grading group can live in an independent
universe.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedCrossedExtension

open CategoryTheory CrossedBraiding MonoidallyIsomorphic
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [BraidedFusionCategory k C]

/-- A crossed braided equivalence together with compatibility of the neutral
markings. -/
def IsEquivalent (X Y : BraidedCrossedExtension k G C) : Prop :=
  ∃ J : CrossedEquivalence X.total.crossing Y.total.crossing,
    MonoidallyIsomorphic (X.inclusion ⋙ J.equiv.toFunctor) Y.inclusion

variable [Finite G] {X Y Z : BraidedCrossedExtension k G C}

@[refl] theorem IsEquivalent.refl (X : BraidedCrossedExtension k G C) :
    X.IsEquivalent X :=
  ⟨CrossedEquivalence.refl _, rightUnitor X.inclusion⟩

@[symm] theorem IsEquivalent.symm (h : X.IsEquivalent Y) : Y.IsEquivalent X := by
  obtain ⟨J,i⟩ := h
  let e := J.equiv.toFunctor.asEquivalence
  let : e.functor.Monoidal := J.monoidal
  let := e.inverseMonoidal
  exact ⟨J.symm,(i.symm.whiskerRight e.inverse).trans
    ((assoc X.inclusion e.functor e.inverse).trans
      (((unit e).symm.whiskerLeft X.inclusion).trans (rightUnitor X.inclusion)))⟩

@[trans] theorem IsEquivalent.trans (h : X.IsEquivalent Y) (g : Y.IsEquivalent Z) :
    X.IsEquivalent Z := by
  obtain ⟨J,i⟩ := h
  obtain ⟨K,j⟩ := g
  exact ⟨J.trans K,(assoc X.inclusion J.equiv.toFunctor K.equiv.toFunctor).symm.trans
    ((i.whiskerRight K.equiv.toFunctor).trans j)⟩

variable (k G C)

/-- The setoid remembers the marking and the crossed structure. -/
def equivalence : Setoid (BraidedCrossedExtension k G C) :=
  ⟨IsEquivalent, IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩

/-- Equivalence classes of braided crossed extensions of a marked category. -/
abbrev Classes := Quotient (equivalence k G C)

variable {k G C}

abbrev classOf (X : BraidedCrossedExtension k G C) : Classes k G C := Quotient.mk _ X

theorem classOf_eq_iff : X.classOf = Y.classOf ↔ X.IsEquivalent Y := Quotient.eq

end CatLib.BraidedCrossedExtension
