/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:53:09 +08:00
-/
module

public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Braidability and tensor equivalence

Tensor equivalences transport the existence of a braiding. In particular,
if a necessary condition for braidability recognizes a braided model
up to tensor equivalence, the condition is sufficient as well.
-/

@[expose] public section
namespace CatLib.TensorCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Braidability can also be tested after replacing the underlying
tensor category, without choosing a braiding on either model. -/
theorem IsTensorEquivalent.braidable_iff {k : Type*} [Semiring k]
    {C D : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (e : IsTensorEquivalent k C D) :
    Nonempty (BraidedCategory C) ↔ Nonempty (BraidedCategory D) := by
  constructor
  · rintro ⟨_⟩
    obtain ⟨F,m,_,eq⟩ := e.symm
    exact ⟨BraidedCategory.ofFullyFaithful F⟩
  · rintro ⟨_⟩
    obtain ⟨F,m,_,eq⟩ := e
    exact ⟨BraidedCategory.ofFullyFaithful F⟩

variable {k : Type*} {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory D]

/-- Recognition of a braided model turns a necessary condition for
braidability into a criterion, without any chosen braiding on the source. -/
theorem IsTensorEquivalent.braidable_iff_of_recognition [Semiring k] [Linear k C] [Linear k D]
    {P : Prop} (model : IsTensorEquivalent k C D ↔ P)
    (necessary : ∀ [_b : BraidedCategory C], P) : Nonempty (BraidedCategory C) ↔ P :=
  ⟨fun ⟨_⟩ => necessary,fun h => (model.mpr h).braidable_iff.mpr ⟨inferInstance⟩⟩

/-- A braided normal form on any chosen braiding gives a tensor
equivalence as soon as some braiding exists. -/
theorem IsTensorEquivalent.of_braided_normal_form [CommSemiring k] [Linear k C] [Linear k D]
    (braidable : Nonempty (BraidedCategory C))
    (recognize : ∀ [_b : BraidedCategory C], Nonempty (LinearBraidedEquivalence k C D)) :
    IsTensorEquivalent k C D := by
  obtain ⟨_⟩ := braidable
  exact ((isBraidedEquivalent_iff_nonempty k C D).mpr recognize).isTensorEquivalent

end CatLib.TensorCategory
