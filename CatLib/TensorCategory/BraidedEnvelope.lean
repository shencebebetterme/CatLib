/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Braided linear monoidal categories generated under finite direct sums by the same braided
category are braided equivalent.
-/
public import CatLib.CategoryTheory.MatMonoidal.MapMat
public import CatLib.TensorCategory.Functor.Equivalence.Laws

@[expose] public section
/-! # Uniqueness of the braided additive envelope -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] CategoryTheory.Mat_.matrixMonoidalStruct
  CategoryTheory.Mat_.matrixMonoidal CatLib.TensorCategory.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided
  CategoryTheory.Mat_.mapMatMonoidal CategoryTheory.Mat_.mapMatBraided

universe w v u₀ u₁ u₂

namespace CatLib.TensorCategory

section Equivalence

variable {A : Type u₀} [Category.{v} A] [Preadditive A]
  {W : Type u₁} [Category.{v} W] [Preadditive W] [HasFiniteBiproducts W]

omit [HasFiniteBiproducts W] in
/-- Every object of a category is a direct sum of one object: itself. -/
theorem exists_bicone_id (Z : W) :
    ∃ (n : ℕ) (a : Fin n → W) (b : Bicone fun i => (𝟭 W).obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) :=
  ⟨1, fun _ => Z, biproduct.bicone fun _ : Fin 1 => Z, ⟨biproduct.isBilimit _⟩,
    ⟨biproductUniqueIso fun _ : Fin 1 => Z⟩⟩

variable (W) in
/-- The embedding of a preadditive category with finite direct sums into its additive envelope
is an equivalence. -/
theorem isEquivalence_embedding : (Mat_.embedding W).IsEquivalence := by
  have := matLift_isEquivalence (𝟭 W) exists_bicone_id
  have : (Mat_.embedding W ⋙ matLift (𝟭 W)).IsEquivalence :=
    Functor.isEquivalence_of_iso (embeddingMatLiftIso (𝟭 W)).symm
  exact Functor.isEquivalence_of_comp_right (Mat_.embedding W) (matLift (𝟭 W))

/-- A fully faithful additive functor to a category with finite direct sums, each of whose
objects is a finite direct sum of values of the functor, induces an equivalence of additive
envelopes. -/
theorem isEquivalence_mapMat (J : A ⥤ W) [J.Additive] [J.Full] [J.Faithful]
    (hgen : ∀ Z : W, ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => J.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) : J.mapMat_.IsEquivalence := by
  have := matLift_isEquivalence (𝟭 W) exists_bicone_id
  have := matLift_isEquivalence J hgen
  have : (J.mapMat_ ⋙ matLift (𝟭 W)).IsEquivalence :=
    inferInstanceAs (matLift J).IsEquivalence
  exact Functor.isEquivalence_of_comp_right J.mapMat_ (matLift (𝟭 W))

end Equivalence

end CatLib.TensorCategory
