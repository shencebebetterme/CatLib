/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Bimodule.Ambient
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-! # Bimodules over the trivial algebra -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Bimod.Trivial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right action of the trivial algebra on a bimodule is the right unitor. -/
theorem actRight_eq {B : Mon C} (M : Bimod B (Mon.trivial C)) : M.actRight = (ρ_ M.X).hom := by
  have h : ∀ a : M.X ⊗ 𝟙_ C ⟶ M.X, M.X ◁ 𝟙 (𝟙_ C) ≫ a = (ρ_ M.X).hom → a = (ρ_ M.X).hom := by
    intro a ha
    rwa [whiskerLeft_id, Category.id_comp] at ha
  exact h M.actRight M.actRight_one

variable {R S T U : Mon C}

variable [HasCoequalizers C]

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

end Bimod.Trivial

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

omit [Preadditive C] in
/-- The unit object, as the trivial algebra, is separable. -/
theorem isSeparableAlgebra_trivial : IsSeparableAlgebra (Mon.trivial C).X := by
  refine ⟨(λ_ (𝟙_ C)).inv, ?_, ?_, ?_⟩
  · show (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    simp
  · show 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    monoidal
  · show (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    monoidal

end CatLib.TensorCategory
