module

public import CatLib.Models.WZW

/-! # WZW categories and modular data

Import `CatLib.Modular.WZW` for the all-type theory and `CatLib.Models.WZW`
for concrete categories. We take a simple Dynkin type, the full weight
lattice and a nonnegative integral level. The long roots have norm squared
two. The normalized S-matrix has a positive exponential.

The quantum-group construction is incomplete in general. The two quotient
constructors below require tilting and ribbon input. The concrete models
are independent constructions, with no equivalence to affine modules assumed.
-/

open CatLib CatLib.WZW

/-! ## Concrete categories

`model? t k` returns an optional model. For supported concrete pairs
`model t k` supplies the category `.C`, modular structure, labels and lines.
Use the individual namespaces for explicit tensor product maps.
-/

#check model?
#check model (.A 2) 1
#check model .G₂ 1
#check Model.rank
#check Model.repIso
#check Model.twist
#check Model.rankOne
#check Model.typeA
#check Model.trivial
#check A1.hopfLink_normalizedS
#check A1.verlinde_finrank
#check ALevelOne.tensorLines
#check ALevelOne.sMatrix_eq
#check A2LevelOne.vectorSquare
#check E8LevelOne.hopfLink_normalizedS
#check G2LevelOne.fundamentalSquare
#check G2LevelOne.verlinde_finrank
#check F4LevelOne.hopfLink_normalizedS
#check F4LevelOne.verlinde_finrank

/-! ## Alcove and Kac–Peterson transform in every finite type -/

#check DynkinType
#check Weight
#check DynkinType.coroot_highestRoot
#check DynkinType.shiftedEquiv
#check DynkinType.affine_reduce
#check DynkinType.normalizedS_apply
#check DynkinType.normalizedS_unitary
#check DynkinType.normalizedS_square
#check DynkinType.normalizedS_vacuum
#check DynkinType.normalizedS_qdim
#check Weight.qdim_pos
#check Weight.twist
#check DynkinType.twistMatrix_pow
#check DynkinType.modularRelation
#check DynkinType.anomaly_norm

/-! ## Verlinde algebra and a multiplicity beyond rank one

Complex structure constants come from the normalized character basis.
The Kac–Walton result takes a classical character decomposition. In the
concrete example the value two follows from the adjoint spectrum alone.
-/

#check DynkinType.foldWeightsEquiv
#check DynkinType.characterBasis
#check DynkinType.verlinde_eq
#check DynkinType.verlinde_unit
#check DynkinType.verlinde_assoc
#check DynkinType.kacWalton
#check DynkinType.balancing
#check A2Adjoint.multiplicity

/-! ## Quantum groups and highest vectors -/

#check DynkinType.quantumDatum
#check DynkinType.restricted
#check DynkinType.restricted_hasBijectiveAntipode
#check DynkinType.toRestrictedBialgHom
#check DynkinType.representationCategory
#check DynkinType.GradedRep
#check DynkinType.dividedPowers_eventually_zero
#check Weight.highestQuotient
#check Weight.highestHomEquiv
#check Weight.highestQuotientVacuumIso
#check DynkinType.pivotal
#check DynkinType.pivotalTrace_weightBasis
#check DynkinType.HasWeylCharacter
#check DynkinType.pivotalDim_eq_qdim

-- This is the diagonal operator on homogeneous tensor bases.
-- The root-vector part of the braiding still needs to be constructed.
#check DynkinType.cartanFactor_apply
#check DynkinType.cartanPhase_shift
#check DynkinType.cartanPhase_square

/-! ## Conditional construction of the tilting quotient

For a given ribbon category and tilting family, either the scaled Hopf
link calculation or the balancing and tensor splitting data suffice.
The S-matrix is then invertible by the all-type orthogonality proof.
-/

#check AlcoveData
#check AlcoveData.Quotient
#check modularOfAlcove
#check modularOfBalancing
#check Model.ofTilting
#check normalizedS_ofBalancing
#check verlinde_finrank
#check verlinde_nat
