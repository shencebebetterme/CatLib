/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:33:22 +08:00
-/
import CatLib.Models.SlTwo.LevelOne
import CatLib.Models.SlTwo.LevelTwoCategory
import CatLib.Models.SlTwo.Unitary
import CatLib.Models.SlTwo.CategoricalADE

/-! # Client tests for the recoupling construction of `SU(2)ₖ`

The general examples use only the finite coefficient identities. The two
low-level examples use closed data, including the sign of the odd vacuum entry.
-/

noncomputable section
open CatLib CatLib.SlTwo CategoryTheory MonoidalCategory

section
variable {k : ℕ} (D : RecouplingData k)

example : ModularTensorCategory ℂ D.Category := inferInstance
example : FusionCategory ℂ D.Category := inferInstance
example (a : Weight k) : Simple (D.line a) := inferInstance
example (a b c : Weight k) :
    Module.finrank ℂ (D.line c ⟶ D.line a ⊗ D.line b) = fusion k a b c :=
  D.line_multiplicity a b c
example : categoryTable ℂ D.labels = table k := D.categoryTable_eq
example (a : Weight k) : fusionFPDim ℂ (D.labels a).rep = qdim k a := D.fpDim a
example : (RibbonCategory.ribbon (C := D.Category)).θ = D.ribbon.θ := rfl
example : ((RibbonCategory.ribbon (C := D.Category)).sMatrix ℂ).submatrix D.labels D.labels =
    complexS k := D.sMatrix_eq
example (a : Weight k) :
    (D.ribbon.trace (𝟙 (D.line a))).asHom = (qdim k a : ℂ) • 𝟙 (𝟙_ D.Category) :=
  D.trace_line a
example (h : ∀ a b c d x y, star (D.F a b c d x y) = D.F a b c d x y) :
    UMTC D.HilbertCategory := D.unitaryModular h
end

example : ModularTensorCategory ℂ LevelOne.Category := inferInstance
example : LevelOne.semion ⊗ LevelOne.semion ≅ 𝟙_ LevelOne.Category := LevelOne.semionSquare
example : LevelOne.data.ribbon.θ.hom.app LevelOne.semion = Complex.I • 𝟙 LevelOne.semion :=
  LevelOne.twist_semion
example : UMTC LevelOne.data.HilbertCategory := LevelOne.data.unitaryModular LevelOne.data_real

example : ModularTensorCategory ℂ LevelTwo.Category := inferInstance
open CategoryTheory.Limits in
example : LevelTwo.spin ⊗ LevelTwo.spin ≅ 𝟙_ LevelTwo.Category ⊞ LevelTwo.fermion :=
  LevelTwo.spinSquare
example : LevelTwo.data.ribbon.θ.hom.app LevelTwo.spin = Ising.ζ ^ 3 • 𝟙 LevelTwo.spin :=
  LevelTwo.twist_spin
example : LevelTwo.data.F 1 1 1 1 0 0 = -Ising.hadamard := by
  have h := LevelTwo.data.vacuum 1
  rw [LevelTwo.qdim_eq, show LevelTwo.label 1 = 2 by decide] at h
  apply mul_left_cancel₀ (show Ising.dimension 2 ≠ 0 from
    left_ne_zero_of_mul_eq_one (Ising.dimension_mul_F 2))
  rw [h, mul_neg, ← Ising.vacuumEntry 2 |>.trans (ite_eq_left rfl), Ising.dimension_mul_F]
  simp
example : UMTC LevelTwo.data.HilbertCategory := LevelTwo.data.unitaryModular LevelTwo.data_real

#print axioms RecouplingData.modularFusionCategory
#print axioms RecouplingData.unitaryModular
#print axioms LevelOne.modular
#print axioms LevelTwo.modular

-- D₃ coincides with A₃. Higher even levels acquire a second invariant,
-- with one additional invariant for each exceptional diagram.
example : {Z | IsInvariant 0 Z}.ncard = 1 := (invariant_ncard 0).trans (by decide)
example : {Z | IsInvariant 2 Z}.ncard = 1 := (invariant_ncard 2).trans (by decide)
example : {Z | IsInvariant 3 Z}.ncard = 1 := (invariant_ncard 3).trans (by decide)
example : {Z | IsInvariant 4 Z}.ncard = 2 := (invariant_ncard 4).trans (by decide)
example : {Z | IsInvariant 10 Z}.ncard = 3 := (invariant_ncard 10).trans (by decide)
example : {Z | IsInvariant 16 Z}.ncard = 3 := (invariant_ncard 16).trans (by decide)
example : {Z | IsInvariant 28 Z}.ncard = 3 := (invariant_ncard 28).trans (by decide)
example : IsInvariant 16 AffineSl2.exceptionalE7 := ADE.E7.invariant

example (k : ℕ) [Fintype (SimpleClass (SU2 k))] :
    {Z | (RibbonCategory.ribbon (C := SU2 k)).IsInvariant ℂ Z}.ncard = invariantCount k :=
  SU2.invariant_ncard k

example (k : ℕ) [Fintype (SimpleClass (SU2.Hilbert k))] :
    {Z | (RibbonCategory.ribbon (C := SU2.Hilbert k)).IsInvariant ℂ Z}.ncard = invariantCount k :=
  SU2.hilbert_invariant_ncard k

#print axioms SU2.invariant_iff_ade
#print axioms SU2.hilbert_invariant_ncard
