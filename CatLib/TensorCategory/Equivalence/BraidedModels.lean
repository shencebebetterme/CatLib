/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:24:22 +08:00
-/
module

public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.Ribbon.UniquePivot

/-! # Recognizing a braided or ribbon category in a family of models

For a separated family, a single braided comparison gives existence
and uniqueness of its index. If the source pivot is unique, prescribed
ribbon structures on the models give exactly the same indices.
-/

@[expose] public section
namespace CatLib
open CategoryTheory TensorCategory

variable {k : Type*} {I : Type*} {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] (M : I → Type*) [∀ i, Category* (M i)]
  [∀ i, MonoidalCategory (M i)] [∀ i, BraidedCategory (M i)] [∀ i, Preadditive (M i)]

theorem LinearBraidedEquivalence.existsUnique_model [CommSemiring k] [Linear k C]
    [∀ i, Linear k (M i)]
    (separate : ∀ i j, Nonempty (LinearBraidedEquivalence k (M i) (M j)) → i = j)
    (realize : ∃ i, Nonempty (LinearBraidedEquivalence k C (M i))) :
    ∃! i, Nonempty (LinearBraidedEquivalence k C (M i)) := by
  obtain ⟨i,⟨E⟩⟩ := realize
  exact ⟨i,⟨E⟩,fun j ⟨F⟩ => separate j i ⟨F.symm.trans E⟩⟩

theorem RibbonStructure.existsUnique_model_iff_of_unique_pivot (k : Type*) [Field k]
    [Linear k C] [RightRigidCategory C] [∀ i, Linear k (M i)] [∀ i, RightRigidCategory (M i)]
    (s : RibbonStructure C) (r : ∀ i, RibbonStructure (M i)) (u : Subsingleton (PivotalStructure C)) :
    (∃! i, IsRibbonEquivalent k s.θ (r i).θ) ↔
      ∃! i, Nonempty (LinearBraidedEquivalence k C (M i)) :=
  existsUnique_congr fun i => (s.ribbon_iff_braided_of_unique_pivot k (r i)).trans
    (isBraidedEquivalent_iff_nonempty k C (M i))

end CatLib
