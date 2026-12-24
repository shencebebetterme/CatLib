/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.OrbitDimension
public import CatLib.TensorCategory.Equivariantization.FusionDoubleCoset
public import CatLib.TensorCategory.Equivariantization.OrbitSummands
public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
public import CatLib.TensorCategory.Equivariantization.StabilizerExtension
public import CatLib.TensorCategory.Equivariantization.StabilizerProjective

/-! # Fusion rules of equivariantizations of fusion categories

Sebastian Burciu and Sonia Natale (2019). [Source](https://arxiv.org/abs/1206.6625v2)

Split tensor products by double cosets and compute their multiplicities by projective intertwiners on triple stabilizers.

[Paper 61 · scope and proofs](../../docs/papers/Symmetry.md#p61)
-/

open CatLib

-- Proposition 2.1 and Corollaries 2.2, 2.13. A simple equivariant object
-- restricts to a single orbit with constant multiplicity. The multiplicity
-- space is irreducible for the stabilizer extension, with scalar weight one.
#check EquivariantObject.semisimple_obj_of_simple
#check EquivariantObject.exists_nonzero_iff_orbit
#check EquivariantObject.finrank_hom_act_obj
#check CategoricalGroupAction.StabilizerLift.groupExtension_central
#check CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_scalar
#check CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_irreducible
#check EquivariantObject.compositionFPDim_simple

-- The chosen lifts give the two-cocycle and projective action in (2.7)–(2.8).
#check ProjectiveRep.normalizedSection
#check ProjectiveRep.sectionFactor_unit
#check ProjectiveRep.sectionFactor_change
#check CategoricalGroupAction.StabilizerLift.stabilizer_cocycle
#check CategoricalGroupAction.StabilizerLift.projectiveMultiplicity_apply

-- Proposition 2.16 and the reduction in (3.2). The target is arbitrary,
-- including a tensor product of two equivariant objects.
#check CategoricalGroupAction.StabilizerLift.multiplicityHomEquiv
#check CategoricalGroupAction.StabilizerLift.multiplicityHomEquiv_apply
#check CategoricalGroupAction.StabilizerLift.finrank_multiplicityHom
#check CategoricalGroupAction.StabilizerLift.exists_mono_iff_intertwiner
#check CategoricalGroupAction.StabilizerLift.projectiveHomEquiv
#check CategoricalGroupAction.StabilizerLift.projective_multiplicity
#check CategoricalGroupAction.StabilizerLift.exists_mono_iff_projective

-- Lemma 3.3 and Corollary 3.4. The projection of a pair is determined
-- by the double coset of the relative element.
#check CosetPair.relative_eq_iff
#check CosetPair.orbitEquiv
#check CategoricalGroupAction.orbitLabel_supports
#check CategoricalGroupAction.smul_pair_iff
#check CategoricalGroupAction.comp_orbitProjection
#check CategoricalGroupAction.doubleCoset_decomposition

-- Lemma 3.5 and Proposition 3.6. The two output multipliers are inverted
-- in the action on the three-point space.
#check Semisimple.tensorSewEquiv
#check CategoricalGroupAction.transportFusion_apply
#check CategoricalGroupAction.transport_tensorEval
#check CategoricalGroupAction.InertiaIsos.mul_inv
#check CategoricalGroupAction.InertiaIsos.mul_hom
#check CategoricalGroupAction.InertiaIsos.fusionOperator_mul
#check CategoricalGroupAction.InertiaIsos.fusionRepresentation
#check CategoricalGroupAction.InertiaIsos.channelRepresentation_apply
#check CategoricalGroupAction.permutes_channels

-- Theorem 3.9. Restrict to an orbit representative, then use the
-- diagonal action of the triple stabilizer on that tensor channel.
#check PermutedSummands.invariantsEquiv
#check ProjectiveRep.orbitHomEquiv
#check CategoricalGroupAction.channelHomEquiv
#check CategoricalGroupAction.fusionHomEquiv
#check CategoricalGroupAction.fusionHomEquiv_apply
#check CategoricalGroupAction.fusion_multiplicity
#check CategoricalGroupAction.fusion_doubleCoset

-- Corollary 3.11. One can test any pair of translates for occurrence.
#check CategoricalGroupAction.exists_constituent
#check CategoricalGroupAction.constituent_iff_channel
