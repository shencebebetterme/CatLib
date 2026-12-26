/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.Functor.
-/
module
/-
Lemmas on tensor functors, tensor equivalence and braided equivalence.
-/
public import CatLib.TensorCategory.Functor.Equivalence.Laws

@[expose] public section
/-! # Tensor functors and tensor equivalences: first properties -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Functor

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

namespace IsFaithfulExactLinear

variable {F : C ⥤ D} [F.Monoidal]

end IsFaithfulExactLinear

end Functor

section Equivalent

variable (k : Type w) [Field k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

variable {k C D}

end Equivalent

section Trans

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- Tensor equivalence is transitive. -/
theorem IsTensorEquivalent.trans (h₁ : IsTensorEquivalent k C D)
    (h₂ : IsTensorEquivalent k D E) : IsTensorEquivalent k C E := by
  obtain ⟨F, hM, hF, hE⟩ := h₁
  obtain ⟨G, hM', hG, hE'⟩ := h₂
  exact ⟨F ⋙ G, inferInstance, hF.comp hG, inferInstance⟩

end Trans

end CatLib.TensorCategory
