/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.GradedHilbert.Recoupling
public import CatLib.Models.Ising.Category

/-! # The unitary Ising realization -/

@[expose] public section
noncomputable section
open CatLib.Ising
namespace CatLib.RankThree

private theorem hadamard_real : star hadamard = hadamard := by
  have hs : hadamard ^ 2 = (Real.sqrt (1/2) : ℂ) ^ 2 := by
    rw [hadamard_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h <;> rw [h] <;> simp

/-- Every Ising F-symbol is real in the normalized Hadamard basis. -/
theorem ising_associator_real (a b c d x y : Label) :
    star (recoupling.F a b c d x y) = recoupling.F a b c d x y := by
  change star (value (fSymbol a b c d x y)) = value (fSymbol a b c d x y)
  unfold fSymbol
  split_ifs <;> simp [value, ζ_pow_eight, hadamard_real]

/-- The complex Ising fusion category has a unitary tensor realization. -/
def isingUnitaryModel : GradedHilbert.UnitaryModel Category :=
  GradedHilbert.ofRealRecoupling recoupling ising_associator_real

end CatLib.RankThree
