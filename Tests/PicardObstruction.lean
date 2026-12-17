/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:16:01 +08:00
-/
import CatLib.FusionCategory.Grading.PicardObstruction

/-! # The fourth obstruction from binary products alone -/

noncomputable section
open CategoryTheory CatLib PicardMultiplication
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P : PicardMultiplication k G B} (w : P.HasReassociation)
    {a : P.Reassociation} (h : P.CompatibleReassociation a) (v : P.obstruction₄ w = 0)

example : P.obstruction₄ w = h.hasDefect.obstruction₄ := obstruction₄_eq w h
example : (P.homogeneousGrading a).Correction := h.correction v
example : P.obstruction₄ w = 0 ↔ Nonempty (P.homogeneousGrading a).Correction :=
  obstruction₄_eq_zero_iff_correction w h

variable [Finite G] [IsAlgClosed k]

example : P.obstruction₄ w = 0 ↔ ∃ s, Nonempty ((P.homogeneousGrading a).FusionRealization s) :=
  obstruction₄_eq_zero_iff w h
example : FusionCategory k (extension w v).Total := inferInstance
example : (extension w v).grading.IsFaithful := (extension w v).faithful
example : (extensionMarking w v).functor.Monoidal := inferInstance
example (g : G) : (P.piece g).carrier ≌ (extension w v).grading.Component g :=
  extensionComponent w v g

#print axioms PicardMultiplication.obstruction₄
#print axioms PicardMultiplication.obstruction₄_eq
#print axioms PicardMultiplication.obstruction₄_eq_zero_iff_correction
#print axioms PicardMultiplication.obstruction₄_eq_zero_iff
#print axioms CompatibleReassociation.correctionTorsor
#print axioms PicardMultiplication.extension
#print axioms extensionMarking
#print axioms extensionComponent
