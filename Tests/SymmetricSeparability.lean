/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:00:35 +08:00
-/
import CatLib.FusionCategory.Symmetric.Separability

/-! # From an explicit duality to a proper connected étale algebra -/

noncomputable section
open CategoryTheory MonoidalCategory MonObj CatLib

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    (pos : IsPositiveSymmetric C) (A : C) [MonObj A] [IsCommMonObj A]
    (connected : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    (t : A ⟶ 𝟙_ C) (p : ExactPairing A A) (cap : p.evaluation' = μ[A] ≫ t)

include pos connected cap in
example : IsConnectedEtaleAlgebraObject ℂ A := by
  let := FrobeniusPairing.isIso_toDual_of_pairing t p cap
  exact ⟨⟨inferInstance, pos.separable_of_pairing A connected t⟩, connected⟩

include pos connected cap in
example (i : SimpleClass C) (hi : i ≠ fusionUnitClass ℂ) (f : i.rep ⟶ A) (hf : f ≠ 0) :
    ¬ IsCompletelyAnisotropic ℂ C := by
  let := FrobeniusPairing.isIso_toDual_of_pairing t p cap
  exact pos.not_anisotropic_of_pairing A connected t i hi f hf

#print axioms isIso_of_finrank_one_end
#print axioms FrobeniusPairing.isIso_toDual_of_pairing
#print axioms FrobeniusPairing.separable_of_connected_comultiplication
#print axioms FrobeniusPairing.separable_of_connected_pairing
#print axioms IsConnectedEtaleAlgebraObject.not_anisotropic
#print axioms IsPositiveSymmetric.drinfeldTrace_ne_zero
#print axioms IsPositiveSymmetric.separable_of_pairing
#print axioms IsPositiveSymmetric.not_anisotropic_of_pairing
