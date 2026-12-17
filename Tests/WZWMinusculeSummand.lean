/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:12:44 +08:00
-/
import CatLib.Modular.WZW.MinusculeMultiplicity

/-! # A minuscule tensor step through the first affine wall -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (a b : Weight t k)
  (hb : b.IsMinuscule) (c : Weight t (k+1))

include hb in
example (f : c.closedModule hk ⟶ a.integrableModule ⊗ b.integrableModule) (hf : f ≠ 0) :
    ∃ ν : b.Orbit, c.degree = a.degree + t.dynkinCoordinates ν.val :=
  Weight.minuscule_summand hk a b hb c f hf

include hb in
example : Module.finrank ℂ (c.closedModule hk ⟶ a.integrableModule ⊗ b.integrableModule) ≤ 1 :=
  Weight.minuscule_multiplicity hk a b hb c

#print axioms DynkinType.highest_rightCoeff
#print axioms Weight.minuscule_summand
#print axioms Weight.minuscule_multiplicity
