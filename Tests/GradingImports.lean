/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 00:07:39 +08:00
-/
import CatLib.FusionCategory.Grading
import CatLib.Models.FiniteGroups

/-! General grading and group constructions are independent of low-rank classification. -/

assert_not_exists CatLib.RankThree.grothendieck_ring_classification
  CatLib.FusionGrading.prime_square_classification_of_charZero

open CategoryTheory CatLib

example {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [FusionCategory k C] (h : IsWeaklyGroupTheoreticalFusion k C) :
    IsWeaklyIntegralFusion (C := C) k :=
  h.weaklyIntegral

example {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (h : Isocategorical G H) : Nat.card G = Nat.card H := h.card_eq

#print axioms IsWeaklyGroupTheoreticalFusion.weaklyIntegral
#print axioms Isocategorical.card_eq
