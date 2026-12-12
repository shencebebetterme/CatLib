module

public import CatLib.FusionCategory.FusionMultiplicity.Extract
public import CatLib.FusionCategory.FusionChannels.Braiding
public import CatLib.FusionCategory.FusionChannels.Gauge
public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.ModularFunctor.TorusSurgery
public import CatLib.Modular.HigherGaussGalois

/-! # Papers 65–70. Surface blocks, torus actions and surgery

See `Topology.md` for editions, conventions and hypotheses. The proofs
use categorical Hom spaces and the ordinary fusion matrices. No
identification with analytic conformal blocks or a topological field
theory is assumed.
-/

open CatLib CatLib.FusionCenter CatLib.ModularFunctor

/-! ## 65. Moore–Seiberg. Classical and quantum conformal field theory -/

-- Genus-zero consistency, (4.6)–(4.8). Recover a scalar pentagon,
-- change trivalent bases, and build coherent maps on graded objects.
#check FusionMultiplicity.Rules.Associativity.symbol_pentagon
#check FusionChannels.Recoupling.pentagon_gauge
#check FusionChannels.associator_pentagon
#check FusionChannels.Recoupling.braided
#check CategoryTheory.BraidedCategory.yang_baxter

/-! ## 66. Beauville. Conformal blocks, fusion rules and the Verlinde formula -/

-- Propositions 5.9 and 6.3. The handle insertion is diagonal in the
-- character basis. Its vacuum multiplicity is the surface block dimension.
#check hopf_handle_value
#check handleMatrix_diagonal
#check handle_label_diagonal
#check handle_vacuum_formula
#check fusionMatrix_handleObject
#check fusionMatrix_surfaceObject
#check surfaceBlock_verlinde

/-! ## 67. Lyubashenko. Invariants of 3-manifolds and projective representations -/

-- Sections 1.3 and 6.3, semisimple closed torus only.
-- The Hopf matrix and inverse twists give the projective action.
#check sMatrix_pow_four_over
#check sMatrix_mul_inverseTwist_cube_over
#check exists_ribbonProjectiveRepresentation_over

/-! ## 68. Bantay. On generalizations of Verlinde's formula -/

-- The indicator evaluation below (9) for the elliptic involution.
#check torus_involution_entry
#check torus_involution_trace

/-! ## 69. Ng–Schopieray–Wang. Higher Gauss sums of modular categories -/

-- Theorem 4.1, equation (4.10), nonnegative indices and nonvanishing.
#check galois_normalized_weight
#check higherGaussSum_galois
#check higherGaussSum_ne_zero_of_coprime

/-! ## 70. Reshetikhin–Turaev. Invariants of 3-manifolds via link polynomials -/

-- First Kirby move at the level of the surgery normalization.
#check positive_mul_negativeGaussSum
#check surgeryScalar_split
#check surgeryScalar_blowup
