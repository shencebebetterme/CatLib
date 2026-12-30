/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.MatCompletion.
-/
module
public import CatLib.TensorCategory.MatCompletion

@[expose] public section
/-! # Equivalences from the completion under finite direct sums -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w v u₁ u₂ u₃ u₄

section MatLift

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [Preadditive A]
  {E : Type u₂} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- Two fully faithful linear functors from the same category, to categories with finite
biproducts each of whose objects is a finite direct sum of values of the functor, have
linearly equivalent targets, by an equivalence that carries the first functor to the
second. -/
theorem exists_equivalence_of_fullyFaithful [Linear k A] [Linear k E]
    {E' : Type u₃} [Category.{v} E'] [Preadditive E'] [HasFiniteBiproducts E'] [Linear k E']
    (G : A ⥤ E) [G.Additive] [G.Linear k] [G.Full] [G.Faithful]
    (G' : A ⥤ E') [G'.Additive] [G'.Linear k] [G'.Full] [G'.Faithful]
    (hgen : ∀ Z : E, ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => G.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z))
    (hgen' : ∀ Z : E', ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => G'.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) :
    ∃ (F : E ≌ E') (_ : F.functor.Additive) (_ : F.functor.Linear k),
      Nonempty (G ⋙ F.functor ≅ G') := by
  have := matLift_isEquivalence G hgen
  have := matLift_isEquivalence G' hgen'
  let e : Mat_ A ≌ E := (matLift G).asEquivalence
  let e' : Mat_ A ≌ E' := (matLift G').asEquivalence
  have : e.functor.Additive := inferInstanceAs (matLift G).Additive
  have : e.functor.Linear k := inferInstanceAs ((matLift G).Linear k)
  have : e.inverse.Additive := e.inverse_additive
  have : (e.inverse ⋙ matLift G').Additive := inferInstance
  refine ⟨e.symm.trans e', inferInstanceAs (e.inverse ⋙ matLift G').Additive,
    inferInstanceAs ((e.inverse ⋙ matLift G').Linear k), ⟨?_⟩⟩
  exact Functor.isoWhiskerRight (embeddingMatLiftIso G).symm (e.inverse ⋙ matLift G') ≪≫
    Functor.isoWhiskerLeft (Mat_.embedding A)
      (Functor.isoWhiskerRight e.unitIso.symm (matLift G')) ≪≫
    embeddingMatLiftIso G'

end MatLift

section AdditiveEnvelope

variable {A : Type u₁} [Category.{v} A] [Preadditive A]
  {W : Type u₂} [Category.{v} W] [Preadditive W] [HasFiniteBiproducts W]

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

end AdditiveEnvelope

end CatLib.TensorCategory
