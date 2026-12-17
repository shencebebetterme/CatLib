/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:31:01 +08:00
-/
module

public import CatLib.Models.Ising.Witt
public import CatLib.FusionCategory.Witt.Fermion

/-! # The fermion in the Ising models and their conjugates -/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory MonoidalCategory FusionChannels Witt
set_option backward.isDefEq.respectTransparency false
theorem hasFermion_conjugate (X : Model ℂ) (σ : ℂ ≃+* ℂ) (h : X.HasFermion) :
    (X.conjugate σ).HasFermion := h

theorem fermion_self :
    channels.crossingHom braiding fermion fermion = -𝟙 _ := by
  apply channels.lineTensor_hom_ext
  intro c hc
  have h : braiding 1 1 c = -1 := by
    change fusion 1 1 c at hc
    simp [braiding, rSymbol, hc, value, exchangeExponent, ζ_pow_eight]
  rw [← neg_one_smul ℂ, component_smul_apply]
  simp [lineTensorGenerator, channels.crossingHom_pure channels_symmetric, h]

/-- The line of label one has square the tensor unit and self-braiding `−1`. -/
theorem fermionModel : model.HasFermion :=
  ⟨fermion, ⟨fermionTensorFermion⟩, fermion_self⟩

/-- The underlying additive braided category is unchanged by conjugation. -/
theorem fermionModel21 (σ : ℂ ≃+* ℂ) : (model21 σ).HasFermion :=
  hasFermion_conjugate model (twistField σ) fermionModel

/-- The Galois conjugate also has a fermion. -/
theorem fermionModel7 (σ : ℂ ≃+* ℂ) : (model7 σ).HasFermion :=
  hasFermion_conjugate _ σ (fermionModel21 σ)

end CatLib.Ising
