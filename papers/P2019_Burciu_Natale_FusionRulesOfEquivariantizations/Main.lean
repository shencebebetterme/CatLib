/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.OrbitDimension
public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
public import CatLib.TensorCategory.Equivariantization.StabilizerCentral
public import CatLib.TensorCategory.Equivariantization.StabilizerExtension
public import CatLib.TensorCategory.Equivariantization.StabilizerIrreducible

/-! # Fusion rules of equivariantizations of fusion categories

Sebastian Burciu and Sonia Natale (2019). [Source](https://arxiv.org/abs/1206.6625v2)

Determine the orbit and dimension of a simple equivariant object and prove irreducibility of the stabilizer representation.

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
