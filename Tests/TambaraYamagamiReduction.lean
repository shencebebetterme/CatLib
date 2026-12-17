/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:49:43 +08:00
-/
import CatLib.Models.TambaraYamagami.GoodReduction

/-! # Reductions of the Tambara–Yamagami tensor categories -/

open CatLib CatLib.TambaraYamagami CatLib.FusionMultiplicity

variable {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]

-- A prime dividing the global dimension can still be good.
example (h : Odd (Fintype.card A)) :
    HasRecouplingReduction ℂ (TambaraYamagami.Category χ τ) 2 :=
  (goodPrime_iff χ τ Nat.prime_two).mpr (by obtain ⟨n,e⟩ := h; omega)

-- The obstruction applies even if a different basis or set of labels is chosen.
example {p : ℕ} (hp : p.Prime) (h : p ∣ Fintype.card A)
    (P : RecouplingPresentation ℂ (TambaraYamagami.Category χ τ)) :
    ¬ P.form.CanSpecialize p :=
  fun e => (goodPrime_iff χ τ hp).mp ⟨P,e⟩ h

#print axioms finite_residue_of_nonunit
#print axioms nonunit_of_le_integralAway
#print axioms Rules.RigidForm.exists_finiteType_model_in
#print axioms Rules.RigidForm.canSpecialize_of_integralAway
#print axioms IsSymmetricBicharacter.pow_card
#print axioms parameter_mem_integralAway
#print axioms canSpecialize
#print axioms goodPrime_iff
