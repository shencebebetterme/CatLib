/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:44:44 +08:00
-/
import CatLib.FusionCategory.NonsphericalNondegeneracy

open CatLib CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)

example (S : ClosedSimpleClasses k C) [CharZero k] :
    (S.restrictedSMatrix ψ).rank = Nat.card S.CentralizerComponent :=
  S.rank_restrictedSMatrix ψ

example [CharZero k] : IsUnit (BraidedFusionTrace.normalizedSMatrix ψ) ↔ IsMugerNondegenerate C :=
  normalizedSMatrix_isUnit_iff_muger ψ

#print axioms ClosedSimpleClasses.columnForm_eq_zero_iff
#print axioms ClosedSimpleClasses.card_centralizerComponents_of_isUnit
#print axioms normalizedSMatrix_isUnit_iff_muger
