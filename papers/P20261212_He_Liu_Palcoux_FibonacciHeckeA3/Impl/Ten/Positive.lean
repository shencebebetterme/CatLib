/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Normalize
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Generators

/-! # The normalized Fibonacci generators of a positive Hecke category -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules

open Actions CategoryTheory MonoidalCategory
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)

include H in
theorem only_unit (i : SimpleClass C) (h : IsTensorInvertible i.rep) :
    i = fusionUnitClass ℂ := by
  obtain ⟨j,rfl⟩ := H.e.surjective i
  have dim := fusionFPDim_rep_of_invertible ℂ (H.e j) h
  rw [hecke_dimensions ℂ H.e H.unit H.fusion] at dim
  by_cases e : j = 0
  · exact e ▸ H.unit
  have pos := (show ∀ a, a ≠ 0 → 0 < (word a).length by decide +kernel) j e
  exact False.elim ((one_lt_pow₀ Real.one_lt_goldenRatio pos.ne').ne dim.symm)

/-- The Hecke column and positivity force the local path bases. -/
theorem local_of_positive (pu : IsPseudoUnitary C) (c : Color) :
    Nonempty (CatLib.Fibonacci.Local (H.e (generator c)).rep) := by
  have dim := (H.positiveA3 pu).dimension c
  obtain ⟨e⟩ := fibonacci_tensor_square ℂ (H.sd c) dim H.only_unit
  exact Fibonacci.local_of_square pu _ dim e

end CatLib.MoritaClassification.HeckeRules
