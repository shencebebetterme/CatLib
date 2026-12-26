/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.MatCompletion.
-/
module
public import CatLib.TensorCategory.MatCompletion

@[expose] public section
/-! # Tensors of morphisms and the completion under finite direct sums -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃ u₄

section MatLift

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [Preadditive A]
  {E : Type u₂} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

attribute [local instance] matCompletionLinear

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

section Equivalence

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E']

end Equivalence

end CatLib.TensorCategory
