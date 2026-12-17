/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:28:28 +08:00
-/
import CatLib.FusionCategory.Obstruction.Schur
import CatLib.FusionRing.Analysis.HigherSchur

/-! # Operator, character and categorical clients of the Schur test -/

open CategoryTheory CatLib
open scoped TensorProduct ComplexOrder
variable {I A C : Type*} [Fintype I] [Ring A] [Category* C] (B : BasedRingData I A)
  (u : B.IsUnital)

example (x : ℂ ⊗[ℤ] A) (i : I) :
    (B.fourier u).symm x i = (B.basis.baseChange ℂ).repr x i / (B.fpDim (B.basis i) : ℂ) :=
  B.fourier_symm_apply u x i

example (χ : I → A →+* ℂ) (distinct : Function.Injective χ) :
    B.HasDualSchur u ↔ ∀ a b c, 0 ≤ B.schurSum (χ a) (χ b) (χ c) :=
  B.dualSchur_iff u χ distinct

example [UnitaryRibbonFusionCategory C] (Q : Categorification B ℂ C)
    (α β : A →+* ℂ) (χ : Fin 2 → A →+* ℂ) :
    0 ≤ ∑ i, α (B.basis i) * β (B.basis i) * (∏ j, χ j (B.basis i)) /
      (B.fpDim (B.basis i) : ℂ) ^ 2 := by
  simpa using B.higherSchur_nonneg Q.unitary_dualSchur α β χ

example [UnitaryRibbonFusionCategory C] {α β γ : A →+* ℂ}
    (h : ¬ 0 ≤ B.schurSum α β γ) : ¬ Nonempty (Categorification B ℂ C) :=
  no_unitaryRibbon_categorification h

#print axioms BasedRingData.fusionBialgebra
#print axioms BasedRingData.fourier_plancherel
#print axioms BasedRingData.fourier_schur
#print axioms BasedRingData.dualConvolution_coeff
#print axioms BasedRingData.character_expansion
#print axioms BasedRingData.positive_iff_character
#print axioms BasedRingData.schurSum_nonneg
#print axioms BasedRingData.dualSchur_iff
#print axioms BasedRingData.higherSchur_nonneg
#print axioms FusionCenter.modular_character_product
#print axioms braided_character_product
#print axioms Categorification.schur_nonneg
#print axioms Categorification.dualSchur
#print axioms Categorification.unitary_dualSchur
#print axioms no_unitaryRibbon_categorification
