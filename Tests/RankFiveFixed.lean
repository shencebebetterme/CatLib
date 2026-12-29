/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:54:03 +08:00
-/
module

import CatLib.Classification.RankFive.FixedSimples

/-! # Prime-order stabilizers and the four-invertible weakly integral case -/

noncomputable section
open CatLib CatLib.RankFive CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5)

include rank

example (pu : IsPseudoUnitary C) (three : Nat.card (Skeleton C)ˣ = 3) :
    IsIntegralFusion (C := C) ℂ ∧ ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep →
      ∃ n : ℕ, fusionFPDim ℂ i.rep = (3 : ℕ) * (n : ℝ) :=
  integral_of_fixed_prime rank pu Nat.prime_three three (fixed_three rank three)

example (four : Nat.card (Skeleton C)ˣ = 4) (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    IsIntegralFusion (C := C) ℂ :=
  integral_of_weak_four rank four weak

#print axioms CatLib.RankFive.integral_of_fixed_prime
#print axioms CatLib.RankFive.integral_of_weak_four
