/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:29:48 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Standardization
public import CatLib.Classification.RankFour.TwoDTwo.SpectrumUniqueness
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
import Mathlib.Tactic.LinearCombination

/-! # A common system of 2D2 structure constants

The construction uses right tensoring by the two generators, explicit
multiplicity bases, and coherence of the resulting endofunctor diagrams.
The global dimension fixes the squared vacuum coefficient and the
quadratic equation then fixes the coefficient itself. The gauges used
throughout act on actual splittings in each of the two categories.

For the related unitary problem see Edie-Michell, Izumi and Penneys,
*Classification of ℤ/2ℤ-quadratic unitary fusion categories*.
The proof here applies to arbitrary complex fusion categories with the
indicated multiplication table, without a dagger or positivity hypothesis.
-/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "L" => Model.evenPart2D2.table_laws

variable {P : Realization ℂ L} {Q : Realization ℂ L}

/-- Two realizations of equal global dimension have the same transition
matrices in suitable bases, including the two repeated
channels in the square of the noninvertible generator. -/
theorem common_matrices (h : TensorCategory.globalDim ℂ P.C = TensorCategory.globalDim ℂ Q.C) :
    ∃ (M : Matrices) (X : Splitting (P.labels 1).rep (P.labels 3).rep)
        (Y : Splitting (Q.labels 1).rep (Q.labels 3).rep),
      X.diagram.Realizes M ∧ Y.diagram.Realizes M := by
  obtain ⟨X,M,u,s⟩ := standardized_of_exclusion P.table_eq Certificate.exclusion
  obtain ⟨Y,N,v,r⟩ := standardized_of_exclusion Q.table_eq Certificate.exclusion
  have a := vacuum_dimension P.table_eq u
  have b := vacuum_dimension Q.table_eq v
  rw [h] at a
  have nz : TensorCategory.globalDim ℂ Q.C - 2 ≠ 0 :=
    left_ne_zero_of_mul (a.trans_ne (by norm_num))
  have sq := mul_left_cancel₀ nz (a.trans b.symm)
  have e : M.C = N.C := by
    linear_combination (s.spec.normal.vacuum - r.spec.normal.vacuum - sq) / 4
  exact ⟨M,X,Y,u,(s.eq r e).symm ▸ v⟩

end CatLib.RankFour.TwoDTwo
