/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:38:49 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.CrossGram
public import CatLib.LinearAlgebra.GramExtraction

/-! # No root column in the mixed Gram from rank sixteen to rank eight

Deleting a putative root column leaves a Gram with a split integral
factor of width five. Thus any such factor without zero columns would
have width six, contradicting the actual width eight.
-/

@[expose] public section
namespace CatLib
open Matrix

namespace MoritaClassification.Actions.Model

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private def residual : Matrix (Fin 8) (Fin 5) ℤ := !![
  1,0,0,0,0;
  2,0,0,0,0;
  0,1,0,0,0;
  0,0,1,0,0;
  0,0,0,1,0;
  0,0,0,1,1;
  0,0,1,0,1;
  0,1,1,1,0]

private def pivots : Matrix (Fin 5) (Fin 8) ℤ := !![
  1,0,0,0,0,0,0,0;
  0,0,1,0,0,0,0,0;
  0,0,0,1,0,0,0,0;
  0,0,0,0,1,0,0,0;
  0,0,0,0,-1,1,0,0]

private theorem split_residual : pivots * residual = 1 := by
  apply Matrix.ext
  decide +kernel

/-- The existence of a root column would force six nonzero columns,
for either adjacent marking and even for signed integral factors. -/
theorem width_of_sixteen_eight_root (r s : Model)
    (pair : (r = .r16 ∧ s = .r8) ∨ (r = .r16' ∧ s = .r8'))
    {J : Type*} [Fintype J] (F : Matrix (Fin s.rank) J ℤ)
    (gram : F * Fᵀ = r.crossGram s) (dom : ∀ j, ∃ i, F i j ≠ 0)
    (j : J) (unit : IntegralGram.IsUnitColumn F s.root j) :
    Fintype.card J = 6 := by
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact IntegralGram.card_of_unit_column F residual pivots _ j unit
      (by rw [gram]; decide +kernel) split_residual dom
  · exact IntegralGram.card_of_unit_column F residual pivots _ j unit
      (by rw [gram]; decide +kernel) split_residual dom

/-- The overlap width eight rules out the unit column associated with
an algebra map, although the rank-sixteen carrier is a direct summand
of the rank-eight carrier. -/
theorem no_sixteen_eight (r s : Model)
    (pair : (r = .r16 ∧ s = .r8) ∨ (r = .r16' ∧ s = .r8'))
    (F : Matrix (Fin s.rank) (Fin 8) ℤ) (_pos : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = r.crossGram s) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    ¬ ∃ j, IntegralGram.IsUnitColumn F s.root j := by
  rintro ⟨j,unit⟩
  have h := width_of_sixteen_eight_root r s pair F gram dom j unit
  simp at h

end MoritaClassification.Actions.Model
end CatLib
