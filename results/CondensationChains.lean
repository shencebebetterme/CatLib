/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:01:54 +08:00
-/
module

public import CatLib.FusionCategory.AnisotropicQuotient
public import CatLib.FusionCategory.BraidedQuotientFibers
public import CatLib.FusionCategory.Center.CanonicalIntervals
public import CatLib.FusionCategory.DominantLifting
public import CatLib.FusionCategory.DominantSequential
public import CatLib.FusionCategory.EtaleChainTransport
public import CatLib.FusionCategory.EtaleComponents
public import CatLib.FusionCategory.LocalExtensionChains
public import CatLib.FusionCategory.Pointed.AlgebraChains
public import CatLib.FusionCategory.Pointed.AlgebraTransport
public import CatLib.Models.FiniteGroupRepresentations.TannakianTower
public import CatLib.TensorCategory.Equivariantization.CosetDiagram
public import CatLib.TensorCategory.Equivariantization.CosetStages
public import CatLib.TensorCategory.Equivariantization.MaximalCoset

/-! # Condensation in stages

How far can condensation continue after a chosen first algebra? Work in
a braided fusion category over an algebraically closed field. The order
on connected étale classes records existence of an algebra map. A strict
step is a proper extension. The base algebra need not be transparent.

[Guide and hypotheses](../docs/CondensationChains.md) ·
[Examples](../Tests/CondensationChainsReader.lean) ·
[Local module constructions](AnyonCondensation.lean)
-/

open CatLib

/-! ## Components and strict steps

An étale algebra decomposes into dim Hom(𝟙,A) connected factors. An
algebra map from their product to a connected algebra factors through
one projection. In the connected case the ratio FPdim(B)/FPdim(A)
for A ≤ B is the dimension of the corresponding relative algebra. -/

#check IsEtaleAlgebraObject.connected_components
#check connected_decomposition_unique
#check AlgebraBlock.biproductHomEquiv
#check CondensableAlgebraClass.fpIndex_of
#check CondensableAlgebraClass.two_le_fpIndex
#check CondensableAlgebraClass.fpIndex_isIntegral
#check CondensableAlgebraClass.fpDim_dvd
#check CondensableAlgebraClass.covBy_of_fpIndex_lt_four

/-! ## Pointed subalgebras and ordered factorizations

The support correspondence uses actual algebra subobjects. In positive
characteristic the subgroup order must be nonzero in the field. With a
pointed upper endpoint every factorization of the index into integers
greater than one occurs. The saturated chains realize all orderings of
its prime factors. For the canonical algebra the center must be fusion. -/

#check CondensableAlgebraClass.mapEmbeddingIic
#check IsConnectedEtaleAlgebraObject.existsUnique_factor_iff_support_le
#check IsConnectedEtaleAlgebraObject.pointedSubobjectInterval
#check IsConnectedEtaleAlgebraObject.existsUnique_pointedSubalgebra_iff
#check IsConnectedEtaleAlgebraObject.mapPointedSubalgebras_over
#check CondensableAlgebraClass.relativePointedInterval
#check CondensableAlgebraClass.fpIndex_relativePointedInterval
#check CondensableAlgebraClass.exists_intermediate_iff_dvd
#check CondensableAlgebraClass.covBy_iff_prime_fpIndex
#check CondensableAlgebraClass.exists_series_iff_factorization
#check CondensableAlgebraClass.exists_saturated_series_iff
#check CondensableAlgebraClass.length_of_pointed_saturated
#check FusionCenter.canonicalPointedSubobjects
#check FusionCenter.canonicalCharacterSubobjects

/-! ## Longest chains and termination

The product of the successive indices is the endpoint ratio. In n strict
steps the ratio is at least 2ⁿ, with equality precisely for steps of
index two. The coheight of a class is the greatest possible remaining
length. A longest chain ends at a maximal algebra. -/

#check CondensableAlgebraClass.prod_fpIndex
#check CondensableAlgebraClass.pow_length_le_fpIndex
#check CondensableAlgebraClass.fpIndex_eq_pow_length_iff
#check CondensableAlgebraClass.exists_longest_series
#check CondensableAlgebraClass.coheight_bound
#check CondensableAlgebraClass.isMax_bot_iff_anisotropic
#check CondensableAlgebraClass.exists_anisotropic_extension

/-! An étale algebra has at most FPdim(A) augmentations. More generally,
the number of algebra maps A → R(𝟙) for a monoidal adjunction F ⊣ R
with F braided attains this bound exactly when F(A) is a sum of units.
These tests allow disconnected A and arbitrary characteristic. -/

#check IsEtaleAlgebraObject.card_augmentations_eq_iff
#check TensorFunctor.card_hom_induced_eq_iff

/-! ## Changing the base

The local algebra remembers the map from the base. Forgetting that map
surjects onto each corresponding upper interval. A strict chain lifts
from a prescribed starting point. Even the ordered lists of indices
attainable on the way to a maximal endpoint agree. -/

#check CondensableAlgebraClass.terminalSeries_nonempty_iff
#check LocalModules.ambientClasses_image_Ici
#check LocalModules.lift_ambient_series
#check LocalModules.krullDim_condensableClasses
#check LocalModules.terminalSeries_iff
#check LinearBraidedEquivalence.terminalSeriesEquiv

/-! ## Dominant tensor functors over arbitrary fields

Here C is a multitensor category, D is a finite multitensor category,
and F ⊣ R is a monoidal adjunction with F dominant. Preservation of
separability for all algebras reduces to the induced unit R(𝟙).

If F is braided, R compares commutative extensions over any fixed base.
For linear braided F, right modules and local modules over every
commutative B in D correspond to those over R(B). When R(𝟙) is separable,
the comparison of extensions restricts to connected étale targets.

[Examples over arbitrary fields](../Tests/DominantVacuum.lean) -/

#check IsDominant.rightAdjoint_preserves_separability_iff
#check IsDominant.commMon_extensions
#check IsDominant.exists_forgetIso
#check IsDominant.rightModules_rightAdjoint
#check IsDominant.localModules_rightAdjoint
#check IsDominant.connectedEtale_extensions
#check IsDominant.lift_algebraMap

/-! ## Braided tensor functors in characteristic zero

Return to braided fusion categories over an algebraically closed field
of characteristic zero. For a braided tensor functor F, a monoidal
adjunction F ⊣ R makes R preserve étale algebras. Assume now that F
is linear. Then R also preserves connectedness. If F is fully faithful,
F(R(B)) gives the greatest class in the image below [B]. If F is dominant,
R identifies connected étale algebras in the target with connected étale
extensions of R(𝟙) in the source, including the structure map.
Complete anisotropy of the target can be tested on carriers in the source. -/

#check IsEtaleAlgebraObject.rightAdjoint
#check IsConnectedEtaleAlgebraObject.rightAdjoint
#check CondensableAlgebraClass.exists_greatest
#check IsDominant.connectedEtale_under
#check IsDominant.terminalSeries_rightAdjoint_iff
#check IsDominant.isMax_induced_iff
#check IsDominant.completelyAnisotropic_iff
#check TensorExactSequence.etale_equivalence_iff

/-! ## Restriction to subgroups

For a braided tensor action of a finite group G with |G| invertible
in the field, condensing functions on G/H gives the H-equivariantization.
Anisotropy of the original category makes this construction apply to all
connected étale algebras of its equivariantization. Descent through an
intermediate subgroup is compatible with the quotient projections.
The final Tannakian statement reconstructs a representation model in
characteristic zero before choosing either algebra of a tower. -/

#check EquivariantObject.cosetCondensation
#check EquivariantObject.freeLocalCosetCondensation
#check EquivariantObject.regular_isTop_iff
#check EquivariantObject.condensation_is_restriction
#check EquivariantObject.cosetRelativeNatIso
#check EquivariantObject.cosetStageComparison
#check EquivariantObject.eq_cosetStageComparison
#check EquivariantObject.cosetChangeStage_comp
#check IsTannakian.restriction_tower

/-! ## A common action for all dominant braided functors

In characteristic zero the largest Tannakian subcategory of the Müger
center contains every transparent étale algebra. De-equivariantization
there gives one presentation of the source as Bᴳ. Each dominant linear
braided tensor functor out of the source becomes restriction to some
H ≤ G with a monoidal comparison. The index [G : H] is the ratio of
global Frobenius–Perron dimensions. Continuing the procedure gives
nested subgroups of G. Forgetting G gives the common quotient of
greatest index, with a factorization through every such functor.

[Applications](../Tests/DominantRestriction.lean) ·
[DMNO, §3.8](../papers/P2010_DavydovEtAl_WittGroup/Main.lean) -/

#check Parity.etale_neutral
#check ClosedSimpleClasses.exists_greatest_transparent_tannakian
#check Deequivariantization.etale_quotient
#check IsDominant.equivalence_iff_augmentation
#check IsDominant.restriction_of_isSum
#check IsDominant.exists_equivariant_restriction
#check exists_restriction_model
#check IsDominant.trivializes_transparent_etale
#check IsDominant.restriction_in_stages
#check IsDominant.restriction_le_in_stages
#check exists_weakly_terminal_braided_quotient
#check exists_common_multiple_braided_indices

/-! ## Comparing quotients over the source

Over any field, a comparison between two braided quotients consists
of a tensor functor and a monoidal natural isomorphism over the source.
The comparison inherits additivity, linearity and compatibility with
the braiding. Every endomorphism is invertible, and quotients of a
target correspond to quotients under the original arrow.

[Examples](../Tests/BraidedQuotient.lean) -/

#check IsDominant.additive_of_comp
#check IsDominant.linear_of_comp
#check IsDominant.braided_of_triangle
#check IsDominant.isEquivalence_of_fixed_images
#check BraidedQuotient.Triangle.isIso_iff
#check BraidedQuotient.isIso_iff_nonempty_reverse
#check BraidedQuotient.nonempty_iso_iff
#check BraidedQuotient.underEquivalence
#check BraidedQuotient.Triangle.fiberEquiv

/-! Over any field, every algebra map between the induced units lifts
to a comparison triangle. Two lifts of the same map admit a unique
compatible monoidal isomorphism. These triangles compose across
independent object and Hom universes. -/

#check RightModules.scalarExtensionMonoidal
#check IsDominant.rightModuleEquivalence
#check IsDominant.freeIso_monoidal
#check BraidedQuotient.homEquiv
#check BraidedQuotient.homEquiv_comp
#check BraidedQuotient.homEquiv_mono
#check IsDominant.factor_of_algebraMap
#check IsDominant.factorAlgebraMap_eq_iff_unique
#check TensorFunctor.factorAlgebraMap_comp
#check IsDominant.isEquivalence_iff_isIso_factorAlgebraMap
#check IsDominant.equivalence_of_induced_iso
#check IsDominant.equivalence_iff_induced_iso
#check BraidedQuotient.exists_resized

/-! The numerical criterion uses algebraic closedness. Identifying the
entire category of quotients with transparent connected étale algebras
also uses characteristic zero. -/

#check IsDominant.isEquivalence_factor_iff_globalFPDim
#check IsDominant.factor_iff_induced_le
#check BraidedQuotient.transparentEquivalence

/-! ## Weak terminality and the index

Weak terminality of Q means every quotient admits a comparison to Q.
Comparison of two given weakly terminal quotients works over any field.

Over an algebraically closed field of characteristic zero, Q is weakly
terminal exactly when it trivializes all transparent étale algebras. The
automorphism group of Q has order equal to its index. Comparisons to Q
extend along arbitrary arrows, with the number of extensions given by
the relative index. These consequences are developed in CatLib. -/

#check IsWeaklyTerminalBraidedQuotient.comparison
#check IsWeaklyTerminalBraidedQuotient.isEquivalence_of_triangle
#check IsDominant.weaklyTerminal_iff_isEquivalence
#check IsDominant.weaklyTerminal_iff_etale
#check IsDominant.weaklyTerminal_iff_mugerCenter
#check IsDominant.weaklyTerminal_iff_maximal_induced
#check IsDominant.weaklyTerminal_iff_greatest_index
#check BraidedQuotient.card_hom_eq_iff
#check BraidedQuotient.card_fiber
#check BraidedQuotient.card_aut
#check BraidedQuotient.exists_post_automorphism
#check BraidedQuotient.injective_iff
#check BraidedQuotient.coseparator_iff
#check BraidedQuotient.terminal_iff
