/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:32:14 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.TwoPrimaryDivisibility
public import CatLib.FusionCategory.Sphericalization.BalancedCentralSign

/-! # Two-primary multiplicity divisibility in the balanced spherical cover -/

open CategoryTheory CatLib CatLib.BalancedCover CatLib.FusionCenter CatLib.IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover

example (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :
    ∃ v : ℕ, ∀ (X : Cover C) (n : ℕ),
      2^(n-v) ∣ Module.finrank ℂ (signObject C ⟶ tensorPowerObject X (2^n)) :=
  exists_two_pow_dvd_finrank_tensorPower (coverPivotal C) (coverPivotal_spherical C)
    (centralSign C) (centralSign_twist C)

#print axioms Module.End.dvd_finrank_of_trace_pow_zero
#print axioms Module.End.two_pow_dvd_finrank_of_trace_mem
#print axioms exists_two_pow_dvd_finrank_tensorPower
