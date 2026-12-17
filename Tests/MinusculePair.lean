/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:04:32 +08:00
-/
import CatLib.HopfAlgebra.Quantum.MinusculePair

/-! # Dominant sums in pairs of minuscule orbits -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
noncomputable section
variable {k ι Ω Γ : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]
  [Fintype Ω] [DecidableEq Ω] [Fintype Γ] [DecidableEq Γ]
  (D : Datum k ι) (o : MinusculeOrbit D.A Ω) (p : MinusculeOrbit D.A Γ)

example (hA : D.A.det ≠ 0) (μ : ι → ℕ) (x : Ω) (y : Γ)
    (h : ∀ i, o.label x i + p.label y i = (μ i : ℤ)) :
    ∃ v : (MinusculeOrbit.Pair.modulePair D o p).obj.V,
      GradedHighest μ (MinusculeOrbit.Pair.modulePair D o p) v := by
  obtain ⟨c,hx,hc⟩ := MinusculeOrbit.Pair.coefficients D o hA x
  exact ⟨_, MinusculeOrbit.Pair.highest D o p μ c hc ⟨(x,y), funext h⟩ hx⟩

#print axioms MinusculeOrbit.Pair.coefficients
#print axioms MinusculeOrbit.Pair.highest
#print axioms MinusculeOrbit.realizable_pair
