/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:59:28 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.StrictModular

/-! # Positive pivotal traces and strict C*-models

A complex fusion category admits a C*-structure on its underlying linear
category. For a given pivot, positivity of the right dimensions on simple
identities characterizes existence of a dagger making the trace pairing
positive definite. This step makes no claim about the tensor constraints.

For a unitary fusion category the original dagger does respect tensor
products. The word model then gives a strict C*-tensor category in the
same universes, with positive trace for the canonical spherical pivot.
In the modular case evaluation also preserves braiding, twist and every
scalar value of the right trace.

These are general categorical results. Applying them to a quantum group
semisimplification requires constructing its fusion or unitary structure
and checking the relevant dimensions.
-/

open CatLib

#check FusionCategory.exists_hilbert_model
#check FusionCategory.nonempty_cstar
#check CyclicTrace.hermitian_of_simple
#check CyclicTrace.positive_of_simple
#check PivotalStructure.exists_positivePairing_iff
#check PivotalStructure.positivePairing_of_simple
#check Strictification.strictMonoidalEquivalence_unitary
#check Strictification.exists_strict_model
#check Strictification.exists_strict_spherical_model
#check RibbonStructure.rightTrace_map_iff
#check Strictification.exists_strict_modular_model
