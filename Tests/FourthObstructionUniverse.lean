/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:12:40 +08:00
-/
module

import CatLib.FusionCategory.Grading.LiftedClassification
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Obstruction and action on the original grading group -/

open CategoryTheory CatLib MonoidalSimplex
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

section Complex

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C)
    {H : Type 1} [Group H] [Finite H] (L : Discrete H ⥤ BraidedAut ℂ C) [L.Monoidal]
include nd

example : BraidedAut.fourthObstructionULift nd L =
    fourthPullbackULift L (BraidedAut.fourthKInvariant ℂ C nd) :=
  BraidedAut.fourthObstructionULift_eq_pullback nd L

example (h : BraidedAut.fourthObstructionULift nd L = 0) :
    Nonempty (LiftedExtension L) ∧
    ∃! T : AddTorsor (groupCohomology (trivialAssociatorCoefficients H (ULift.{1} ℂˣ)) 3)
        (LiftedExtension.Classes L),
      ∀ ξ (E F : LiftedExtension L),
        T.vadd ξ E.classOf = F.classOf ↔ LiftedExtension.IsTwistULift ξ E F := by
  rw [BraidedAut.fourthObstructionULift_eq_pullback] at h
  exact ⟨(BraidedAut.nonempty_liftedExtension_iff_fourthPullbackULift nd L).mpr h,
    BraidedAut.liftedExtension_torsor_ulift nd L h⟩

-- A cocycle on the actual group can be computed in either small presentation.
example {G J : Type} [Group G] [Group J] [Finite G] [Finite J]
    (e : G ≃* H) (i : J ≃* H) (E F : LiftedExtension L)
    {z : H → H → H → ℂˣ} (hz : IsAssociatorCocycle z) :
    ((E.reindex e).cocycleTwist nd (hz.comap e.toMonoidHom)).IsEquivalent (F.reindex e) ↔
      ((E.reindex i).cocycleTwist nd (hz.comap i.toMonoidHom)).IsEquivalent (F.reindex i) :=
  (E.isTwistULift_cocycle_iff nd F e hz).symm.trans (E.isTwistULift_cocycle_iff nd F i hz)

end Complex

section Coordinates

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C)
    {G : Type} [Group G] [Finite G] {L : Discrete G ⥤ BraidedAut ℂ C} [L.Monoidal]
    (X E F : LiftedExtension L)

example :
    E.IsEquivalent F ↔
      (X.classification nd).symm E.classOf = (X.classification nd).symm F.classOf :=
  (X.classifiedBy_twist nd).equiv_iff E F

end Coordinates

section Arbitrary

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C) {H : Type (max u v)} [Group H] [Finite H]
    (L : Discrete H ⥤ BraidedAut k C) [L.Monoidal]
include nd

example : ∃! x, BraidedAut.IsFourthObstructionULift nd L x := by
  obtain ⟨κ,_,w⟩ := BraidedAut.fourth_obstruction_classification_ulift (H := H) nd
  exact ⟨_,((w L).1 (fourthPullbackULift L κ)).mpr rfl,fun x => ((w L).1 x).mp⟩

end Arbitrary

#print axioms BraidedAut.fourth_obstruction_classification_ulift
#print axioms BraidedAut.fourthObstructionULift_precomp
#print axioms LiftedExtension.existsUnique_torsor
#print axioms LiftedExtension.isTwistULift_cocycle_iff
