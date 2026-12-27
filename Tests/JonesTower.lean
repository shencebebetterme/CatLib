/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:11:26 +08:00
-/
import CatLib.OperatorAlgebra.Subfactor.TowerBasis
import CatLib.OperatorAlgebra.VonNeumann.JonesTowerRelations

open CatLib.Subfactor VonNeumannAlgebra

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (τ δ : ℝ) (hτ : jonesIndex N M = ENNReal.ofReal τ⁻¹)
    (hδ : 0 < δ) (hδτ : δ ^ 2 * τ = 1) :
    ∃ (σ : (H →L[ℂ] H) → ℂ) (ht : M.IsTrace σ)
        (B : Basis (Inclusion.ofFactors hNM hN.1 hM.1 ht)), ENNReal.ofReal B.index = jonesIndex N M := by
  obtain ⟨L, e, tr, E, n, b, _, _, _, hb⟩ :=
    (temperleyLieb_jones_relations.{0, 0} N M hN hM hNM τ δ hτ hδ hδτ).1
  exact ⟨_, hb.isTrace, hb.toBasis, hb.jonesIndex_eq_index.symm⟩

#print axioms CatLib.Subfactor.temperleyLieb_jones_relations
