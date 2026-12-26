/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Left and right duals of simple objects of a multifusion category.
-/
public import CatLib.CategoryTheory.Semisimple.Fusion
public import CatLib.TensorCategory.SemisimpleDirectSum
public import CatLib.TensorCategory.SemisimpleHom
public import CatLib.TensorCategory.SimpleDual

@[expose] public section
open CatLib
/-!
# The two duals of a simple object of a multifusion category are isomorphic

In a semisimple multitensor category, in particular in a multifusion category, a right dual
`Y` and a left dual `Z` of a simple object `X` are isomorphic
(`CatLib.AdmitsMultitensor.nonempty_iso_of_exactPairing`,
`CatLib.AdmitsMultifusion.nonempty_iso_of_exactPairing`). The coevaluation
`𝟙 ⟶ X ⊗ Y` is not zero, so by semisimplicity there is a nonzero morphism `X ⊗ Y ⟶ 𝟙`;
by the duality between `Z` and `X` it corresponds to a nonzero morphism `Y ⟶ Z` of simple
objects, an isomorphism by Schur's lemma.
-/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a semisimple multitensor category, a right dual `Y` and a left dual `Z` of a simple
object `X` are isomorphic. -/
theorem _root_.CatLib.AdmitsMultitensor.nonempty_iso_of_exactPairing [AdmitsMultitensor k C] [HasSimpleBiproducts C]
    (X Y Z : C) [Simple X] [ExactPairing X Y] [ExactPairing Z X] : Nonempty (Y ≅ Z) := by
  let := AdmitsLocallyFinite.toAbelian k C
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have hη : η_ X Y ≠ 0 := Semisimple.coevaluation_ne_zero X Y (id_nonzero X)
  obtain ⟨g, hg⟩ := HasSimpleBiproduct.exists_ne_zero_symm (CatLib.HasSimpleBiproducts.decompose (𝟙_ C))
    (CatLib.HasSimpleBiproducts.decompose (X ⊗ Y)) hη
  have hφ : Semisimple.tensorLeftHomLinearEquiv (k := k) Y Z X (𝟙_ C) g ≫ (ρ_ Z).hom ≠ 0 := by
    intro h0
    apply hg
    apply (Semisimple.tensorLeftHomLinearEquiv (k := k) Y Z X (𝟙_ C)).injective
    rw [map_zero, ← cancel_mono (ρ_ Z).hom, h0, zero_comp]
  have := AdmitsMultitensor.simple_of_exactPairing k X Y
  have := AdmitsMultitensor.simple_of_exactPairing_right k Z X
  have := isIso_of_hom_simple hφ
  exact ⟨asIso (Semisimple.tensorLeftHomLinearEquiv (k := k) Y Z X (𝟙_ C) g ≫ (ρ_ Z).hom)⟩

/-- In a multifusion category, a right dual `Y` and a left dual `Z` of a simple object `X`
are isomorphic. -/
theorem _root_.CatLib.AdmitsMultifusion.nonempty_iso_of_exactPairing [AdmitsMultifusion k C] (X Y Z : C) [Simple X]
    [ExactPairing X Y] [ExactPairing Z X] : Nonempty (Y ≅ Z) :=
  letI := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  AdmitsMultitensor.nonempty_iso_of_exactPairing k X Y Z

include k in
/-- In a multifusion category over any field, a simple object `X` is isomorphic to its double dual:
`Xᘁᘁ` is a right dual and `X` is a left dual of the simple object `Xᘁ`. -/
theorem nonempty_iso_rightDual_rightDual [RightRigidCategory C] [AdmitsMultifusion k C]
    (X : C) [Simple X] :
    Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) := by
  have : Simple (Xᘁ : C) := AdmitsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  obtain ⟨e⟩ := AdmitsMultifusion.nonempty_iso_of_exactPairing k (Xᘁ : C) ((Xᘁ : C)ᘁ : C) X
  exact ⟨e.symm⟩

end CatLib.TensorCategory
