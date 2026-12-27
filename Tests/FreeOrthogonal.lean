/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:29:53 +08:00
-/
import CatLib.OperatorAlgebra.CompactQuantumGroup.FreeOrthogonal.Classification
import CatLib.OperatorAlgebra.CompactQuantumGroup.FreeOrthogonal.SUqEquivalence

open CategoryTheory CatLib CatLib.CompactMatrixQuantumGroup Matrix

variable {n : ℕ} (hn : 2 ≤ n) (F : GL (Fin n) ℂ) (c : ℝ) (hF : IsAdmissibleParameter F c)

include hn hF in
example : IsIrreducibleMatrix (freeOrthogonal F).fund := by
  obtain ⟨u, hi, _, _, _, he, _⟩ := freeOrthogonal_fusion_rules hn F c hF
  have h := hi 1
  rw [he] at h
  exact (UnitaryCorep.isIrreducible_iff _).mp h

include hn hF in
example : ∃ q : ℝ, ∃ hq : q ≠ 0, q * c < 0 ∧
    IsMonoidallyEquivalent (freeOrthogonal F) (SUq q hq) := by
  obtain ⟨⟨q, hq, _⟩, h⟩ := freeOrthogonal_isMonoidallyEquivalent_SUq hn F c hF
  exact ⟨q, hq.2.1, h q hq⟩

include hn hF in
example {m : ℕ} (hm : 2 ≤ m) (F' : GL (Fin m) ℂ) (c' : ℝ)
    (hF' : IsAdmissibleParameter F' c') (q₁ q₂ : ℝ) (hq₁ : IsDeformationParameter F c q₁)
    (hq₂ : IsDeformationParameter F' c' q₂) :
    IsMonoidallyEquivalent (freeOrthogonal F) (freeOrthogonal F') ↔ q₁ = q₂ :=
  (freeOrthogonal_monoidal_classification hn hm F F' c c' hF hF').2.2.1 q₁ q₂ hq₁ hq₂
