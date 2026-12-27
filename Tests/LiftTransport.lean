/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:16:41 +08:00
-/
import CatLib.FusionCategory.Grading.LiftTransport

/-! # The inverse crossed equivalence recovers the unique lift comparison -/

open CategoryTheory CatLib CrossedBraiding LiftComparison

universe u
variable {k : Type u} {G : Type*} [Field k] [Group G] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
    {E E' : BraidedCrossedExtension k G C}

example (x : LiftComparison E.inclusion L)
    (J : CrossedEquivalence E.total.crossing E'.total.crossing)
    (i : E.inclusion ⋙ J.equiv.toFunctor ≅ E'.inclusion) [i.hom.IsMonoidal] :
    ∃ y : LiftComparison E'.inclusion L, ∃! z : LiftComparison E.inclusion L,
      y.Preserves z J.equiv.inverse.toModuleFunctor (inverseMarking J.equiv i) := by
  obtain ⟨y,h⟩ := exists_transport x J i
  have q := h.inverse J.equiv
  exact ⟨y,x,q,fun _ a => Preserves.unique y _ a q⟩

#print axioms CatLib.CrossedBraiding.LiftComparison.existsUnique_transport
