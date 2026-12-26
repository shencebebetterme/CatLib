/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.BraidedAutoequivalence
/-
Lemmas on tensor functors, tensor equivalence and braided equivalence.
-/
public import CatLib.TensorCategory.Functor.Equivalence
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
/-! # Tensor functors and tensor equivalences: first properties -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Inverse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

open Functor.LaxMonoidal Functor.OplaxMonoidal

set_option backward.isDefEq.respectTransparency false in
/-- The monoidal structure that Mathlib puts on the inverse of a monoidal equivalence makes
the equivalence monoidal. -/
theorem isMonoidal_inverseMonoidal {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (e : C ≌ D) [e.functor.Monoidal] :
    letI := e.inverseMonoidal
    e.IsMonoidal :=
  letI := e.inverseMonoidal
  inferInstance

end Inverse

section Equivalent

variable (k : Type w) [Semiring k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Tensor equivalence in terms of equivalences of categories: some equivalence has a
monoidal, additive and linear functor. -/
theorem isTensorEquivalent_iff :
    IsTensorEquivalent k C D ↔
      ∃ (e : C ≌ D) (_ : e.functor.Monoidal), e.functor.Additive ∧ e.functor.Linear k := by
  constructor
  · rintro ⟨F, hM, hF, hE⟩
    exact ⟨F.asEquivalence, hM, hF.additive, hF.linear⟩
  · rintro ⟨e, hM, hA, hL⟩
    exact ⟨e.functor, hM, IsFaithfulExactLinear.of_isEquivalence e.functor, inferInstance⟩

/-- Braided equivalence in terms of equivalences of categories. -/
theorem isBraidedEquivalent_iff [BraidedCategory C] [BraidedCategory D] :
    IsBraidedEquivalent k C D ↔
      ∃ (e : C ≌ D) (_ : e.functor.Braided), e.functor.Additive ∧ e.functor.Linear k := by
  constructor
  · rintro ⟨F, hB, hF, hE⟩
    exact ⟨F.asEquivalence, hB, hF.additive, hF.linear⟩
  · rintro ⟨e, hB, hA, hL⟩
    exact ⟨e.functor, hB, IsFaithfulExactLinear.of_isEquivalence e.functor, inferInstance⟩

variable {k C D}

/-- Braided equivalent categories are tensor equivalent. -/
theorem IsBraidedEquivalent.isTensorEquivalent [BraidedCategory C] [BraidedCategory D]
    (h : IsBraidedEquivalent k C D) : IsTensorEquivalent k C D := by
  obtain ⟨F, hB, hF, hE⟩ := h
  exact ⟨F, inferInstance, hF, hE⟩

/-- Tensor equivalence is symmetric. -/
theorem IsTensorEquivalent.symm (h : IsTensorEquivalent k C D) : IsTensorEquivalent k D C := by
  obtain ⟨e, hM, hA, hL⟩ := (isTensorEquivalent_iff k C D).1 h
  let _ := e.inverseMonoidal
  exact ⟨e.inverse, inferInstance, IsFaithfulExactLinear.of_isEquivalence e.inverse, inferInstance⟩

/-- Braided equivalence is symmetric. -/
theorem IsBraidedEquivalent.symm [BraidedCategory C] [BraidedCategory D]
    (h : IsBraidedEquivalent k C D) : IsBraidedEquivalent k D C := by
  obtain ⟨e, hB, hA, hL⟩ := (isBraidedEquivalent_iff k C D).1 h
  let _ := CatLib.inverseBraided e
  exact ⟨e.inverse, inferInstance, IsFaithfulExactLinear.of_isEquivalence e.inverse, inferInstance⟩

end Equivalent

section Trans

variable {k : Type w} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- Braided equivalence is transitive. -/
theorem IsBraidedEquivalent.trans [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    (h₁ : IsBraidedEquivalent k C D) (h₂ : IsBraidedEquivalent k D E) :
    IsBraidedEquivalent k C E := by
  obtain ⟨F, hB, hF, hE⟩ := h₁
  obtain ⟨G, hB', hG, hE'⟩ := h₂
  exact ⟨F ⋙ G, inferInstance, hF.comp hG, inferInstance⟩

end Trans

section Bundled
variable (k : Type*) [CommSemiring k] (C D : Type*) [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- Equivalence of braided tensor categories can be witnessed by the same
bundled linear braided equivalences used for autoequivalence classes. -/
theorem isBraidedEquivalent_iff_nonempty :
    IsBraidedEquivalent k C D ↔ Nonempty (LinearBraidedEquivalence k C D) := by
  rw [isBraidedEquivalent_iff]
  constructor
  · rintro ⟨e, hb, ha, hl⟩
    exact ⟨{ equiv := e }⟩
  · rintro ⟨e⟩
    exact ⟨e.equiv, e.braided, e.additive, e.linear⟩

end Bundled
end CatLib.TensorCategory
