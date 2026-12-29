/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:19:58 +08:00
-/
module

public import CatLib.Models.SlTwo
public import CatLib.Models.VerlindeTwo

/-! # SU(2)ₖ at every natural level

Use `CatLib.SlTwo.SU2 k` for the complex modular tensor category and
`CatLib.SlTwo.SU2.Hilbert k` for the unitary model. Both take just the
level `k : ℕ`. We use the convention that the weight `a` has spin `a/2`.
-/

open CatLib.SlTwo

/-! ## Generic parameters and the tilting quotient -/

-- At infinite order, tensoring with the fundamental module gives a splitting.
-- The Laurent character identity gives all products of strings and their direct-sum decompositions.
#check Generic.infiniteOrder
#check Generic.existsUnique_string
#check Generic.characterRingEquiv
#check Generic.characterRingEquiv_cls
#check Generic.characterEquiv_expansion
#check Generic.split
#check Generic.tensorStrings
#check Generic.clebschGordan
#check Generic.commute

-- The order of q² is the level plus two. The affine wall is negligible.
-- The alcove exhausts the simples of the divided-power trace quotient.
open CatLib.QuantumSL2
#check Weyl.tensorStable
#check Weyl.wall_isZero
#check Weyl.exhaustive
#check Weyl.multiplicity
#check Weyl.decomposition
#check Weyl.fusionCategory

-- Over ℂ at positive level, any such q gives a linear equivalence with
-- a natural binary comparison. At q = exp(πi/(ℓ+2)) the equivalence
-- admits coherent tensor constraints and preserves the fundamental object.
#check Weyl.su2
#check Weyl.lineIso
#check Weyl.tensorComparison
#check Weyl.su2_monoidal
#check Weyl.su2_monoidal_iff_parameter
#check Weyl.spinHalfIso
#check Weyl.principal_tensor_equivalent
#check Weyl.principal_inv_tensor_equivalent

-- At a primitive eighth root, Clebsch–Gordan maps make the projection
-- monoidal. The quantum trace quotient has three simple classes.
#check CatLib.VerlindeTwo.inc_dividedPower
#check CatLib.VerlindeTwo.proj_dividedPower
#check CatLib.VerlindeTwo.recoupling_on_modules
#check CatLib.VerlindeTwo.Summand.projectionCore
#check CatLib.VerlindeTwo.Summand.rank
#check CatLib.VerlindeTwo.tiltingQuotientEquivalence
#check CatLib.VerlindeTwo.quotientComparisonIsMonoidal

/-! ## The categories and the comparison functor -/

#check SU2
#check SU2.modular
#check SU2.Hilbert
#check SU2.unitaryModular
#check SU2.forgetBases
#check RecouplingData.hilbertEquivalence_braided
#check SU2.forget_twist

/-! ## Simple objects and tensor products -/

-- `Weight k = Fin (k+1)` labels the simple lines `Vₐ`. The canonical
-- biproduct contains `V_c` once when `|a-b| ≤ c ≤ min (a+b) (2k-a-b)`
-- and `a+b+c` is even. All other multiplicities vanish.
#check Weight
#check SU2.line
#check SU2.labels
#check SU2.rank
#check SU2.tensorLines
#check SU2.multiplicity
#check fusion_eq_one_iff
#check SU2.realization

-- `dₐ = [a+1]` is both the positive ribbon dimension and the spectral
-- dimension. For a graded space `X`, sum `dim(Xₐ) * dₐ` over the alcove.
#check SU2.trace_line
#check SU2.line_fpDim
#check qdim_eq_div_sin
#check RecouplingData.fpDim_eq_sum
#check SU2.globalFPDim

/-! ## Braiding, twist and Hopf links -/

-- The exchange on channel `c` has scalar `crossing k a b c`.
-- The Casimir twist is `θₐ = exp(π i a(a+2)/(2(k+2)))`.
#check crossing
#check RecouplingData.braiding_hom
#check crossing_balancing
#check SU2.twist_line
#check twist_def

-- `S(0,0) = 1` for the matrix of categorical traces. Multiplying by
-- `√(2/(k+2)) sin(π/(k+2))` gives the unitary Kac–Peterson matrix.
#check SU2.sMatrix_eq
#check SU2.hilbert_sMatrix
#check sMatrix_eq_div_sin
#check SU2.normalizedS_eq
#check sineMatrix_def
#check verlinde

/-! ## Finite braid images

Jones (1986) and Freedman, Larsen and Wang (2002). We write `k` for the
level, so the order of the squared quantum parameter is `k+2`. Every
complex realization of the fusion table admits a spherical structure.
For any braiding the images are finite exactly at levels 0, 1, 2, 4.
In all other cases the spin-half object gives an infinite image already
on three strands, except at level eight where four strands suffice.
-/

#check spherical_of_table
#check fundamental_bracket
#check infinite_fundamental_image
#check propertyF_tfae
#check propertyF_iff_weaklyIntegral
#check weaklyIntegral_iff
#check nonintegral_two
#check nonintegral_four

/-! ## The associator and its coherence proofs -/

-- The real quantum 6j coefficients use the root `q = exp(π i/(k+2))`.
-- The fundamental pentagon follows from a two-term recurrence. Generation
-- by `V₁` gives the full pentagon and hexagon when `k ≥ 1`.
#check SU2.data
#check racahF
#check Racah.entry
#check racahF_one
#check Racah.series_recurrence
#check racahF_generatorPentagon
#check racahF_pentagon
#check racahF_hexagon
#check racahF_rows
#check racahF_columns

/-! ## Small levels -/

-- At `k = 1` the nontrivial line has twist `i`. At `k = 2` the spin line
-- squares to the sum of the vacuum and the fermion. The even part of
-- the level-three table has Fibonacci fusion.
#check LevelOne.semionSquare
#check LevelOne.twist_semion
#check LevelTwo.spinSquare
#check LevelTwo.twist_spin
#check fusion_fibonacci

#check invariant_iff_ade
#check invariant_ncard
#check SU2.invariant_iff_ade
#check SU2.invariant_ncard
#check SU2.hilbert_invariant_iff_ade
#check SU2.hilbert_invariant_ncard
