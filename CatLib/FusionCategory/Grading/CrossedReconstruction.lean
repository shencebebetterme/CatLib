/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:01:03 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralExtension
public import CatLib.FusionCategory.Grading.CentralSquare
public import CatLib.FusionCategory.Grading.CrossedExtensionClasses
public import CatLib.TensorCategory.Crossed.CrossedUpgrade

/-! # Reconstruction criterion for marked braided crossed extensions

A graded equivalence respecting the central markings already determines
a crossed equivalence. The essential surjectivity of a marking lets us
test central compatibility on its image only.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedCrossedExtension
open CategoryTheory MonoidalCategory CrossedBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (X Y : BraidedCrossedExtension k G C)

/-- The central structure of the neutral marking on the total category. -/
abbrev markedHalf (T : C) : HalfBraiding (X.inclusion.obj T) :=
  letI := X.total.crossing.neutralBraided
  X.total.crossing.neutralHalf (X.marking.equiv.functor.obj T)

theorem preservesNeutral_iff (e : X.total.grading.GradedEquivalence Y.total.grading)
    (i : X.inclusion ⋙ e.equiv.functor ≅ Y.inclusion) :
    X.total.crossing.PreservesNeutral Y.total.crossing e ↔
      PreservesHalfBraiding e.equiv.functor i X.markedHalf Y.markedHalf := by
  let := X.total.crossing.neutralBraided
  let := Y.total.crossing.neutralBraided
  let m (T : C) : X.total.grading.component k _ 1 (X.inclusion.obj T) :=
    (X.marking.equiv.functor.obj T).property
  let n (T : C) : Y.total.grading.component k _ 1 (Y.inclusion.obj T) :=
    (Y.marking.equiv.functor.obj T).property
  have eq (T : C) (Z : X.total.carrier) := Y.total.crossing.neutralIso_left
    (e.preserves 1 _ (m T)) (n T) (i.hom.app T) (e.equiv.functor.obj Z)
  constructor
  · intro p T Z
    simpa only [mapPair,Category.assoc,markedHalf,neutralHalf] using
      ((p _ (m T) Z) =≫ _).trans (eq T Z).symm
  · intro h M hm Z
    let N : X.total.grading.Component 1 := ⟨M,hm⟩
    let T := X.marking.equiv.inverse.obj N
    let j : X.inclusion.obj T ≅ M :=
      (X.total.grading.component k _ 1).ι.mapIso (X.marking.equiv.counitIso.app N)
    have q : mapPair e.equiv.functor (X.total.crossing.neutralIso (m T) Z).hom =
        (Y.total.crossing.neutralIso (e.preserves 1 _ (m T)) (e.equiv.functor.obj Z)).hom :=
      (cancel_mono (e.equiv.functor.obj Z ◁ i.hom.app T)).mp (by
        rw [← eq T Z,mapPair,Category.assoc,Category.assoc]
        exact h T Z)
    apply (cancel_epi (e.equiv.functor.map j.hom ▷ e.equiv.functor.obj Z)).mp
    rw [(mapPair_naturality e.equiv.functor _ _ _).mp
      (X.total.crossing.neutralIso_left (m T) hm j.hom Z),q,
      Y.total.crossing.neutralIso_left (e.preserves _ _ (m T)) (e.preserves _ _ hm)]

/-- Test equivalence using the graded tensor categories with central markings. -/
theorem isEquivalent_iff_graded :
    X.IsEquivalent Y ↔ ∃ e : X.total.grading.GradedEquivalence Y.total.grading,
      ∃ i : X.inclusion ⋙ e.equiv.functor ≅ Y.inclusion,
        i.hom.IsMonoidal ∧ PreservesHalfBraiding e.equiv.functor i X.markedHalf Y.markedHalf := by
  constructor
  · rintro ⟨J,i,hi⟩
    exact ⟨J.toGraded,i,hi,(X.preservesNeutral_iff Y J.toGraded i).mp J.preservesNeutral⟩
  · rintro ⟨e,i,hi,h⟩
    exact ⟨((X.preservesNeutral_iff Y e i).mpr h).upgrade X.faithful Y.faithful,i,hi⟩

end CatLib.BraidedCrossedExtension
