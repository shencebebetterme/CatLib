/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:20:42 +08:00
-/
import CatLib.LieTheory.EnvelopingAlgebra.PrincipalSymbol
import CatLib.LieTheory.HighestWeight.WeightReflection
import CatLib.LieTheory.HighestWeight.FiniteIntegrable
import CatLib.LieTheory.RootSystem.ChamberGalleries
import CatLib.RepresentationTheory.CharacterNorm
import CatLib.RepresentationTheory.SchurBlocks
import CatLib.Modular.AffineCharacters
import CatLib.Modular.WeylDimensionProduct
import CatLib.ModularFunctor.RationalTorus
import CatLib.LinearAlgebra.LagrangianLift

/-! # Using results from both Kirillov readers with subject imports alone -/

open CatLib CatLib.LieTheory

example {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {x y : UniversalEnvelopingAlgebra K L} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  let := PBW.noZeroDivisors K L
  exact mul_ne_zero hx hy

example (κ : ℝ) (hk : 0 < κ) (u d : Fin 3 → ℝ) (hd : ∀ i, d i ∈ Set.Ioo 0 κ)
    (hu : u 0 = κ) : weylSineProduct κ u d = 0 := by
  apply (weylSineProduct_eq_zero_iff hk u d hd).mpr
  exact ⟨0, 1, by simpa using hu⟩

#check CatLib.RepresentationTheory.schur_blocks
#check CatLib.RepresentationTheory.integral_character_directSum_multiplicity
#check CatLib.ModularFunctor.rational_torus_splits
#check finiteDimensional_of_locallyNilpotent_generators
#check finiteDimensional_of_integrable
#check evalWeight_eq_iff_affineOrbit
#check lagrangian_reduction_lift
#check chamber_gallery
#print axioms CatLib.LieTheory.weyl_weight_multiplicity
