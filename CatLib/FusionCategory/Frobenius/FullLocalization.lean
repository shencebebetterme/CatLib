/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:07:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ModularFiber
public import CatLib.FusionCategory.Frobenius.ColumnSupport
public import CatLib.FusionCategory.Frobenius.LocalizedAlgebra

/-! # The local degree-one isomorphism of Lemma 2.4

The comparison is the base change of the original map on every column.
As a consequence, global generation by degree one holds in sufficiently
large multidegrees without localizing.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open BraidCoinvariants ColoredBraid
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (nd : IsMugerNondegenerate M)

local notation "P" => FusionProduct ℂ M M
local notation "F" => color ℂ (ofFusion ℂ M M)
local notation "Q" => (⨁ F)

include r nd

/-- The first assertion of Lemma 2.4, evaluated on any test object. -/
theorem modular_localized (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal F ≤ m) (U : P) :
    Function.Bijective (LocalizedModule.map m.primeCompl (degreeOne Q U)) :=
  localized_bijective_of_simples Q m.primeCompl
    (fun Y _ => modular_localized_simple M r nd m ha Y) U

/-- The same isomorphism in base-change coordinates for the algebra. -/
theorem modular_free (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal F ≤ m) :
    BaseColumns.GeneratedFreely Q (Localization.AtPrime m) :=
  BaseColumns.generatedFreely_of_localization Q m.primeCompl (modular_localized M r nd m ha)

/-- Off the full-content zero locus the cokernel vanishes, so that
every large homogeneous column is a sum of invariant multiples of
degree-one columns. -/
theorem modular_high_degree (U : P) :
    ∃ bound : ℕ, ∀ c : SimpleClass M → ℕ, (∀ i, bound ≤ c i) → ∀ b : U ⟶ grade F c,
      DirectSum.of (columns Q U) (weight c) (b ≫ includeGrade F c) ∈
        LinearMap.range (degreeOne Q U) :=
  high_degree_mem_range F U (degreeOne Q U)
    (fun m _ ha => (modular_localized M r nd m ha U).surjective)

end CatLib.Frobenius.FullFiber
