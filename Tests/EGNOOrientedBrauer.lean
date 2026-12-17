/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:46:41 +08:00
-/
module

import CatLib.RepresentationTheory.OrientedBrauer.Universal

open CategoryTheory Limits CatLib.OrientedBrauer

#check universalProperty
#check universalProperty_apply
#print axioms CatLib.AdditiveEnvelope.completeIso
#print axioms CatLib.AdditiveEnvelope.extend_monoidal_iso
#print axioms circle
#print axioms value_eq
#print axioms evaluate
#print axioms iso_of_positive
#print axioms dimension_generator
#print axioms realizeGenerator
#print axioms iso_of_generator
#print axioms universalProperty
#print axioms universalProperty_apply

noncomputable section
example {k : Type*} [CommRing k] (t : k) : RigidCategory (DeligneGL t) := inferInstance
example {k : Type*} [CommRing k] (t : k) : SymmetricCategory (DeligneGL t) := inferInstance
example {k : Type*} [CommRing k] (t : k) : HasFiniteBiproducts (DeligneGL t) := inferInstance
