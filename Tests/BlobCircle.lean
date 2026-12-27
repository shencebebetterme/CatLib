/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:24:38 +08:00
-/
import CatLib.AlgebraicTopology.Blob.Circle.Hochschild

/-! # The circle comparison and the regular bimodule -/

open CategoryTheory CatLib.BlobComplex.Circle

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]

example : (linearYoneda k C).Linear k := inferInstance

example : ∃ φ : blobComplex k C ⟶ Linear.hochschildComplex k C, QuasiIso φ :=
  (exists_quasiIso_hochschildComplex k C).1

example (n : ℕ) :
    Nonempty ((blobComplex k C).homology n ≅ (Linear.hochschildComplex k C).homology n) :=
  (exists_quasiIso_hochschildComplex k C).2 n

example (R : Type*) [CommRing R] (D : Type*) [Category* D] [Preadditive D] [Linear R D] (n : ℕ) :
    Nonempty ((blobComplex R D).homology n ≅ (Linear.hochschildComplex R D).homology n) :=
  nonempty_homologyIso R D n

#print axioms CatLib.BlobComplex.Circle.nonempty_homologyIso
#print axioms CatLib.BlobComplex.Circle.exists_quasiIso_hochschildComplex
#print axioms CatLib.CyclicNerve.CyclicBar.exists_homologyEquiv_hochschildComplex
#print axioms HomologicalComplex.exists_homologyMap_eq_of_split
#print axioms CatLib.BlobComplex.Circle.exists_homology_zero_iso_skeinModule
#print axioms CatLib.BlobComplex.Circle.nonempty_hochschildZeroIso_skeinModule
