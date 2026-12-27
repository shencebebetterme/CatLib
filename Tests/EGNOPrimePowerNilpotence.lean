/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:31:01 +08:00
-/
import CatLib.FusionCategory.Grading.PrimePowerDescent

#check CatLib.ClosedSimpleClasses.neutralLabels
#check CatLib.ClosedSimpleClasses.neutral_fpDim
#check CatLib.ClosedSimpleClasses.neutral_cyclicExtension
#check CatLib.cyclicallyNilpotent_of_primePower
#check CatLib.nilpotent_of_primePower

#print axioms CatLib.ClosedSimpleClasses.neutral_fpDim
#print axioms CatLib.ClosedSimpleClasses.neutral_cyclicExtension
#print axioms CatLib.cyclicallyNilpotent_of_primePower
#print axioms CatLib.nilpotent_of_primePower


open CategoryTheory CatLib
open scoped Classical

-- R599 keeps the grading on the original category, without restricting any universe.
example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (C : Type*) [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {p n : ℕ}
    (hp : p.Prime) (hn : 0 < n) (h : fusionGlobalFPDim (C := C) k = (p : ℝ) ^ n) :
    (∃ q : FusionGrading k C (Multiplicative (ZMod p)), Function.Surjective q.degree) ∧
      IsNilpotentFusion C := by
  rw [← Nat.cast_pow] at h
  exact ⟨FusionGrading.exists_prime_grading_of_charZero k hp hn.ne' h,
    nilpotent_of_primePower_of_charZero k hp h⟩

#print axioms FusionCategory.exists_small_field_table
#print axioms FusionGrading.exists_prime_grading_of_charZero
#print axioms nilpotent_of_primePower_of_charZero
