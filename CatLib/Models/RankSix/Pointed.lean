/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.GradedVec.GroupTable
public import CatLib.Models.RankSix.Tables
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation

/-! # Pointed categories of rank six -/

@[expose] public section

namespace CatLib

namespace RankSix

/-- Exponents of the cyclic generator in the basis order of R6_1_6. -/
noncomputable def cyclicDegrees : Fin 6 ≃ Multiplicative (Fin 6) :=
  Equiv.ofBijective (![0, 1, 5, 4, 2, 3] : Fin 6 → Fin 6) (by
    change Function.Bijective (![0, 1, 5, 4, 2, 3] : Fin 6 → Fin 6)
    constructor <;> decide)

theorem cyclic_realization :
    categoryTable ℂ (cyclicDegrees.trans (GradedVec.simpleClassEquiv ℂ)) = table .m1_6 := by
  rw [gradedVec_categoryTable]
  exact funext₃ (by decide)

/-- Permutations of three letters in the basis order of R6_1_14. -/
def permutationLabels : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
    Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1]

noncomputable def symmetricDegrees : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective permutationLabels (by
    let : Fintype (Equiv.Perm (Fin 3)) := fintypePerm
    constructor <;> decide)

theorem symmetric_realization :
    categoryTable ℂ (symmetricDegrees.trans (GradedVec.simpleClassEquiv ℂ)) = table .m1_14 := by
  rw [gradedVec_categoryTable]
  exact funext₃ (by decide)

end RankSix
end CatLib
