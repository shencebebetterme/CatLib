/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:55:12 +08:00
-/
module

import CatLib.RepresentationTheory.OrientedBrauer.SignedUniversal

open CategoryTheory Limits CatLib.OrientedBrauer

#check orthogonalUniversal
#check symplecticUniversal
#check signedUniversal_apply
#print axioms CatLib.AdditiveEnvelope.completeMonoidalIso_monoidal
#print axioms signed
#print axioms SignedForm.intertwine
#print axioms SignedForm.map_isometry
#print axioms iso_of_isometry
#print axioms SignedForm.realize_isometry
#print axioms signedUniversal
#print axioms signedUniversal_apply
#print axioms orthogonalUniversal
#print axioms symplecticUniversal

noncomputable section
example {k : Type*} [CommRing k] (t : k) : RigidCategory (DeligneO t) := inferInstance
example {k : Type*} [CommRing k] (t : k) : RigidCategory (DeligneSp t) := inferInstance
example {k : Type*} [CommRing k] (t : k) : SymmetricCategory (DeligneSp t) := inferInstance
example {k : Type*} [CommRing k] (t : k) : HasFiniteBiproducts (DeligneO t) := inferInstance
