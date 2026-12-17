/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:04:39 +08:00
-/
import CatLib.Modular.WZW.Fusion

/-! # Categorical consequences of the WZW Hopf-link formula -/

open CategoryTheory MonoidalCategory CatLib CatLib.WZW
noncomputable section
variable (t : DynkinType) (k : ℕ)

variable {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
  (r : RibbonStructure D) (e : Weight t k ≃ SimpleClass D)
  (unit : e (Weight.vacuum t k) = fusionUnitClass ℂ)
  (s : ℂ) (link : ∀ i j, s * r.sMatrix ℂ (e i) (e j) = t.normalizedS k i j)

example (i j l : Weight t k) :
    t.verlinde k i j l = (Module.finrank ℂ ((e l).rep ⟶ (e i).rep ⊗ (e j).rep) : ℂ) :=
  t.categorical_verlinde k r e unit s link i j l

example (i : Weight t k) : e (t.charge k i) = fusionDualClass ℂ (e i) :=
  t.categorical_charge k r e unit s link i

#print axioms DynkinType.characterBasis_categorical
#print axioms DynkinType.categorical_qdim
#print axioms DynkinType.categorical_product
#print axioms DynkinType.categorical_verlinde
#print axioms DynkinType.categorical_charge
