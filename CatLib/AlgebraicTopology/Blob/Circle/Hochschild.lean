/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1462.
-/
module

public import CatLib.AlgebraicTopology.Blob.Circle.Homology
public import CatLib.CategoryTheory.Homological.SplitComplex
public import CatLib.AlgebraicTopology.Blob.Circle.Skein

@[expose] public section

/-!
# The blob complex of the circle and Hochschild homology: proof

Proof that the blob complex of the circle with coefficients in a linear category computes its
Hochschild homology.
-/

open CategoryTheory

universe u v w

namespace CatLib.BlobComplex.Circle

/-- The circle comparison in homology is valid over any commutative ring.

Shrinking arcs gives a prism homotopy to disjoint or nested closed arcs. The resulting
chains with extra cuts contract in the cut direction. Evaluation over fixed cuts
identifies their homology with the cyclic bar construction, hence with Hochschild homology.
-/
theorem nonempty_homologyIso (k : Type w) [CommRing k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] (n : ℕ) :
    Nonempty ((blobComplex k C).homology n ≅ (Linear.hochschildComplex k C).homology n) := by
  obtain ⟨e₁⟩ := exists_homologyEquiv_bar k C n
  obtain ⟨e₂⟩ := CyclicNerve.CyclicBar.exists_homologyEquiv_hochschildComplex k (C := C) n
  exact ⟨(e₁.trans e₂).toModuleIso⟩

/-- Over a field one chain map realizes the comparison in every degree.

See Morrison–Walker, *The blob complex*, p. 33. -/
theorem exists_quasiIso_hochschildComplex (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [CategoryTheory.Linear k C] :
    (∃ φ : blobComplex k C ⟶ CategoryTheory.Linear.hochschildComplex k C, QuasiIso φ) ∧
      ∀ m : ℕ, Nonempty ((blobComplex k C).homology m ≅
        (CategoryTheory.Linear.hochschildComplex k C).homology m) := by
  have h := nonempty_homologyIso k C
  exact ⟨HomologicalComplex.exists_quasiIso_of_homology_iso fun m ↦ (h m).some, h⟩

/-- Zeroth Hochschild homology computed from arc-supported evaluation relations. -/
theorem nonempty_hochschildZeroIso_skeinModule (k : Type w) [CommRing k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] :
    Nonempty ((Linear.hochschildComplex k C).homology 0 ≅ ModuleCat.of k (SkeinModule k C)) := by
  obtain ⟨e, -⟩ := exists_homology_zero_iso_skeinModule k C
  obtain ⟨h⟩ := nonempty_homologyIso k C 0
  exact ⟨h.symm ≪≫ e⟩

end CatLib.BlobComplex.Circle
