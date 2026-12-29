/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:28:08 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.UnitSlide

/-! # Recovering the unit slide from a comparison of towers

At the first two levels it suffices that every endomorphism in the target
lifts. At level three we only need compatibility with multiplication and
the two embeddings. Neither tower needs braiding data.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Transfer the five algebraic relations along the two-sided inclusions. -/
theorem UnitSlideCriteria.map
    {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
    {X : C} {Y : D}
    {u : Retract (𝟙_ C) X} (v : Retract (𝟙_ D) Y)
    (one : (X ⟶ X) → (Y ⟶ Y))
    (two : (X ⊗ X ⟶ X ⊗ X) → (Y ⊗ Y ⟶ Y ⊗ Y))
    (three : ((X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X) → ((Y ⊗ Y) ⊗ Y ⟶ (Y ⊗ Y) ⊗ Y))
    (surj₁ : Function.Surjective one) (surj₂ : Function.Surjective two)
    (comp₂ : ∀ f g, two (f ≫ g) = two f ≫ two g)
    (comp₃ : ∀ f g, three (f ≫ g) = three f ≫ three g)
    (left₂ : ∀ f, two (X ◁ f) = Y ◁ one f)
    (right₂ : ∀ f, two (f ▷ X) = one f ▷ Y)
    (left₃ : ∀ g, three ((α_ X X X).hom ≫ X ◁ g ≫ (α_ X X X).inv) =
      (α_ Y Y Y).hom ≫ Y ◁ two g ≫ (α_ Y Y Y).inv)
    (right₃ : ∀ g, three (g ▷ X) = two g ▷ Y)
    (proj : one (u.r ≫ u.i) = v.r ≫ v.i)
    {V : X ⊗ X ⟶ X ⊗ X} (h : UnitSlideCriteria u V) : UnitSlideCriteria v (two V) := by
  constructor
  · simpa only [comp₂, right₂, proj] using congrArg two h.left
  · simpa only [comp₂, left₂, proj] using congrArg two h.right
  · simpa only [comp₂, left₂, right₂, proj] using congrArg two h.vacuum
  · intro f
    obtain ⟨a,rfl⟩ := surj₁ f
    simpa only [comp₂, left₂, right₂] using congrArg two (h.single a)
  · intro g
    obtain ⟨a,rfl⟩ := surj₂ g
    have h₃ (f) : three (onLastTwo f) = onLastTwo (two f) := left₃ f
    simpa only [comp₃, h₃, right₃] using congrArg three (h.double a)

/-- The image of the unit slide is forced by the first three levels.
Only the target needs a simple summand whose square covers the category. -/
theorem unitSlide_map (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [FusionCategory k D]
    {X : C} {Y S : D} [Simple S]
    (u : Retract (𝟙_ C) X) (v : Retract (𝟙_ D) Y)
    (s : Retract S Y) (cover : Covers (S ⊗ S))
    (one : (X ⟶ X) → (Y ⟶ Y))
    (two : (X ⊗ X ⟶ X ⊗ X) → (Y ⊗ Y ⟶ Y ⊗ Y))
    (three : ((X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X) → ((Y ⊗ Y) ⊗ Y ⟶ (Y ⊗ Y) ⊗ Y))
    (surj₁ : Function.Surjective one) (surj₂ : Function.Surjective two)
    (comp₂ : ∀ f g, two (f ≫ g) = two f ≫ two g)
    (comp₃ : ∀ f g, three (f ≫ g) = three f ≫ three g)
    (left₂ : ∀ f, two (X ◁ f) = Y ◁ one f)
    (right₂ : ∀ f, two (f ▷ X) = one f ▷ Y)
    (left₃ : ∀ g, three ((α_ X X X).hom ≫ X ◁ g ≫ (α_ X X X).inv) =
      (α_ Y Y Y).hom ≫ Y ◁ two g ≫ (α_ Y Y Y).inv)
    (right₃ : ∀ g, three (g ▷ X) = two g ▷ Y)
    (proj : one (u.r ≫ u.i) = v.r ≫ v.i) :
    two (unitSlide u) = unitSlide v :=
  (UnitSlideCriteria.map v one two three surj₁ surj₂ comp₂ comp₃
    left₂ right₂ left₃ right₃ proj (unitSlide_criteria u)).unique k s cover

end CatLib.TensorLink
