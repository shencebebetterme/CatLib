/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:01:54 +08:00
-/
module

public import CatLib.FusionCategory.AnisotropicQuotient
public import CatLib.FusionCategory.DominantLifting
public import CatLib.FusionCategory.DominantRestriction
public import CatLib.FusionCategory.DominantSequential
public import CatLib.FusionCategory.EtaleChainTransport
public import CatLib.FusionCategory.EtaleComponents
public import CatLib.FusionCategory.LocalExtensionChains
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

/-! ## Braided tensor functors in characteristic zero

For a linear braided tensor functor F, a monoidal adjunction F ⊣ R
makes R preserve connected étale algebras. If F is fully faithful,
F(R(B)) gives the greatest class in the image below [B]. If F is dominant,
R identifies connected étale algebras in the target with connected étale
extensions of R(𝟙) in the source, including the structure map.
Complete anisotropy of the target can be tested on carriers in the source. -/

#check IsConnectedEtaleAlgebraObject.rightAdjoint
#check CondensableAlgebraClass.exists_greatest
#check IsDominant.exists_forgetIso
#check IsDominant.connectedEtale_under
#check IsDominant.localModules_rightAdjoint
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
