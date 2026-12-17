/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:43:03 +08:00
-/
import CatLib.TensorCategory.SchurObstruction

open CategoryTheory CatLib

example {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [Abelian C] [Linear k C]
    [LocallyFinite k C] [MonoidalCategory C] (growth : HasSubexponentialGrowth C) (X : C) :
    ∃ n : ℕ, ∀ a : MonoidAlgebra k (Equiv.Perm (Fin n)) →ₗ[k]
      (tensorPowerObject X n ⟶ tensorPowerObject X n), ¬ Function.Injective a :=
  growth.exists_degree_not_injective X

#print axioms finrank_hom_shortExact_le
#print axioms finrank_shortExact_hom_le
#print axioms ObjectCompositionSeries.finrank_hom_le
#print axioms HasSubexponentialGrowth.exists_degree_not_injective
#print axioms HasSubexponentialGrowth.exists_annihilated_simple_ideal
