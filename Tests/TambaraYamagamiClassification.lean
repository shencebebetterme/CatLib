/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:23:51 +08:00
-/
import CatLib.Models.TambaraYamagami.Classification

/-! Check classification without importing categorical realization or complex analysis. -/

open CatLib CatLib.TambaraYamagami CatLib.Recoupling

variable {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [Field k]
  (χ : A → A → kˣ) (τ : k) [h : IsParameterPair χ τ]

example (v : Label A → Label A → Label A → kˣ) :
    ∃! p : (A → A → kˣ) × k, IsParameterPair p.1 p.2 ∧
      ∃ u, gaugeTransform u (gaugeTransform v (fSymbol χ τ)) = fSymbol p.1 p.2 :=
  (isFusionSystem_iff_existsUnique _).mp (h.fusionSystem.gauge v)

example (ψ : A → A → kˣ) (σ : k) (v : Label A → Label A → Label A → kˣ)
    (e : gaugeTransform v (fSymbol χ τ) = fSymbol ψ σ) : τ = σ :=
  (parameters_eq_of_gauge e).2

#print axioms CatLib.TambaraYamagami.IsFusionSystem.normalForm
#print axioms CatLib.TambaraYamagami.isFusionSystem_iff_existsUnique
#print axioms CatLib.TambaraYamagami.nonempty_parameterIso_iff_gauge
