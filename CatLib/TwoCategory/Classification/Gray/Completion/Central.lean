/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The completion of a linear Gray category with a central functor.
-/
public import CatLib.TwoCategory.Classification.Centre.Lift
public import CatLib.TwoCategory.Classification.Gray.Completion.Dense

@[expose] public section
/-!
# The completion over a braided category

* `CatLib.HigherCategory.GrayCategories.completed`: the completion of linear Gray categories with a
  central functor from a braided category.
* `CatLib.HigherCategory.GrayCategories.completedInclusion`: the inclusion.
* `CatLib.HigherCategory.GrayCategories.completed_map_twist`: the completion carries twists to twists.
-/

universe w u v₁ u₁

open CategoryTheory CatLib.TwoCategory

namespace CatLib.HigherCategory.GrayCategories

open MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The inclusion in the completion is additively dense. -/
theorem isAdditivelyDense_completionInclusion (D : LinearGrayCat.{w, u} k ι) :
    IsAdditivelyDense (completionInclusion.app D) :=
  (isDenseEmbedding_completionInclusion D).isAdditivelyDense

/-- The completion of a linear Gray category with a central functor. -/
noncomputable def completed : CentralCat.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E :=
  centralLift completionInclusion isAdditivelyDense_completionInclusion

/-- The inclusion in the completion. -/
noncomputable def completedInclusion : 𝟭 (CentralCat.{w, u} k ι E) ⟶ completed :=
  centralLiftInclusion completionInclusion isAdditivelyDense_completionInclusion

/-- The inclusion in the completion is a dense embedding. -/
theorem isDenseEmbedding_completedInclusion (X : CentralCat.{w, u} k ι E) :
    IsDenseEmbedding (completedInclusion.app X).functor :=
  isDenseEmbedding_completionInclusion X.toGrayCat

/-- The completion carries twists to twists. -/
theorem completed_map_twist (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) :
    completed.map ((CentralCat.twist θ).app X) = (CentralCat.twist θ).app (completed.obj X) :=
  centralLift_map_twist _ _ θ X

end CatLib.HigherCategory.GrayCategories
