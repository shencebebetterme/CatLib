/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 10:59:47 +08:00
-/
import CatLib.FusionCategory.Finiteness.IntegralRank

/-! # The class equation counts multiplicities and ignores absent summands -/

open CategoryTheory CatLib

example : 5 ≤ weaklyIntegralDimensionBound 17 := by
  apply le_of_weighted_class_equation (J := Fin 3) ![1, 4, 0] ![1, 1, 7]
  · decide
  · decide
  · exact ⟨0, by decide, rfl⟩
  · decide

universe u v
example {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    (hw : IsWeaklyIntegralFusion (C := C) ℂ) :
    fusionGlobalFPDim (C := C) ℂ ≤ weaklyIntegralDimensionBound (Nat.card (SimpleClass C)) :=
  weaklyIntegral_globalFPDim_le_of_rank_le hw le_rfl

example {I : Type*} (C : I → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, FusionCategory ℂ (C i)] (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) ℂ)
    (r : ℕ) (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ r) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal :=
  finite_weaklyIntegral_tensor_family C hw hr

#print axioms le_of_weighted_class_equation
#print axioms FusionCenter.Restriction.vacuum_fpDim_dvd
#print axioms weaklyIntegral_globalFPDim_le_of_rank_le
#print axioms finite_weaklyIntegral_dimensions_of_rank_le
#print axioms finite_weaklyIntegral_tensor_family
#print axioms finite_weaklyIntegral_ribbon_quotient
