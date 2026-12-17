/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:25:15 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Equivalence classes of categorifications

The identification with the based ring is part of a categorification in EGNO
4.10.1. A linear tensor equivalence respects it precisely when each labelled
simple is carried to the simple with that same label. There is no finite-rank
assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory
universe v w u

section Equivalences

variable {I R : Type*} [Ring R] {B : BasedRingData I R} {k : Type*} [Field k]
  {C D Z : Type*} [Category* C] [Category* D] [Category* Z]
  [Abelian C] [Abelian D] [Abelian Z] [Linear k C] [Linear k D] [Linear k Z]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory Z]
  [RigidCategory C] [RigidCategory D] [RigidCategory Z]
  [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalPreadditive Z]
  [SemisimpleMultitensorCategory k C] [SemisimpleMultitensorCategory k D]
  [SemisimpleMultitensorCategory k Z]
  {P : Categorification B k C} {Q : Categorification B k D} {W : Categorification B k Z}

/-- A linear tensor equivalence respecting the specified identification
of the simple classes with the basis of the ring. -/
def BasedEquivalent (P : Categorification B k C) (Q : Categorification B k D) : Prop :=
  ∃ E : C ≌ D, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
    ∀ i : I, Nonempty (E.functor.obj (P.indices i).rep ≅ (Q.indices i).rep)

theorem BasedEquivalent.refl (P : Categorification B k C) : P.BasedEquivalent P :=
  ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 C).Linear k),
    ⟨inferInstanceAs (𝟭 C).Monoidal⟩, fun _ => ⟨Iso.refl _⟩⟩

theorem BasedEquivalent.symm (h : P.BasedEquivalent Q) : Q.BasedEquivalent P := by
  obtain ⟨E, lin, ⟨mon⟩, e⟩ := h
  let := E.inverseMonoidal
  exact ⟨E.symm, inferInstanceAs (E.inverse.Linear k), ⟨inferInstance⟩, fun i =>
    ⟨E.inverse.mapIso (e i).some.symm ≪≫ (E.unitIso.app _).symm⟩⟩

theorem BasedEquivalent.trans (h : P.BasedEquivalent Q) (g : Q.BasedEquivalent W) :
    P.BasedEquivalent W := by
  obtain ⟨E, lin, ⟨mon⟩, e⟩ := h
  obtain ⟨F, lin', ⟨mon'⟩, f⟩ := g
  exact ⟨E.trans F, inferInstanceAs ((E.functor ⋙ F.functor).Linear k), ⟨inferInstance⟩,
    fun i => ⟨F.functor.mapIso (e i).some ≪≫ (f i).some⟩⟩

end Equivalences

/-- A semisimple multitensor category with a specified based-ring identification. -/
structure SemisimpleModel {I R : Type*} [Ring R] (B : BasedRingData I R) (k : Type u) [Field k] where
  C : Type v
  [category : Category.{w} C]
  [multitensor : MultitensorCategory k C]
  [semisimple : SemisimpleMultitensorCategory k C]
  identification : Categorification B k C

attribute [instance] SemisimpleModel.category SemisimpleModel.multitensor SemisimpleModel.semisimple

namespace SemisimpleModel

variable {I R : Type*} [Ring R] {B : BasedRingData I R} {k : Type u} [Field k]

/-- The simple representative marked by the basis element i. -/
abbrev simple (M : SemisimpleModel B k) (i : I) : M.C := (M.identification.indices i).rep

/-- Based equivalence of the two identifications, with the ambient category bundled. -/
abbrev Equivalent (M N : SemisimpleModel B k) : Prop :=
  M.identification.BasedEquivalent N.identification

/-- Keep all basis labels fixed when passing to the quotient. -/
def equivalenceRel (B : BasedRingData I R) (k : Type u) [Field k] : Setoid (SemisimpleModel B k) where
  r := Equivalent
  iseqv := ⟨fun M => BasedEquivalent.refl M.identification, fun h => h.symm, fun h g => h.trans g⟩

/-- The class of a categorification in its given object and morphism universes. -/
def classOf (M : SemisimpleModel B k) : Quotient (equivalenceRel B k) := Quotient.mk _ M

theorem classOf_eq_iff (M N : SemisimpleModel B k) : M.classOf = N.classOf ↔ M.Equivalent N :=
  Quotient.eq

end SemisimpleModel
end CatLib.Categorification
