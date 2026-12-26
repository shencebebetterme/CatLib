/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative.Associativity
public import CatLib.FusionCategory.ModularExtension.Relative.Product
public import CatLib.FusionCategory.ModularExtension.Relative.ProductExists
public import CatLib.CategoryTheory.Semisimple.BiadditiveExtension

@[expose] public section
/-! # The minimal extensions over a symmetric fusion category form a group and torsors -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CatLib.FusionCategory StandardForms.GaloisSignature

universe v u w u₁

namespace CatLib.TensorCategory

/-- Minimal extensions have the same class exactly when they are equivalent. -/
theorem MinimalMext.mk_eq_iff {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {E₁ E₂ : MinimalExtension B} :
    (Quot.mk _ E₁ : MinimalMext B) = Quot.mk _ E₂ ↔ LinearBraidedEquivalence.Over ℂ E₁.ι E₂.ι :=
  have h : Equivalence fun E₁ E₂ : MinimalExtension B => LinearBraidedEquivalence.Over ℂ E₁.ι E₂.ι :=
    ⟨fun _ => .refl _, .symm, .trans⟩
  ⟨fun h' => h.eqvGen_iff.1 (Quot.eqvGen_exact h'), fun h' => Quot.sound h'⟩

variable {E : Type w} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {η : E ⥤ C} [η.Braided]

namespace MinimalExtension

section Facts

variable {E₁ E₁' E₃ E₃' : MinimalExtension C} {E₂ E₂' : MinimalExtension E}

/-- The relative product is well defined. -/
theorem isEquivalentExtension_product
    (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι))
    (h' : IsRelativeProduct η (𝟭 E) E₁'.ι E₂'.ι E₃'.ι (η ⋙ E₃'.ι))
    (h₁ : LinearBraidedEquivalence.Over ℂ E₁.ι E₁'.ι) (h₂ : LinearBraidedEquivalence.Over ℂ E₂.ι E₂'.ι) :
    LinearBraidedEquivalence.Over ℂ E₃.ι E₃'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h
  exact h.isEquivalentExtension E₃'.isMinimalExtension h' h₁ h₂

/-- Division is well defined. -/
theorem isEquivalentExtension_division
    (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι))
    (h' : IsRelativeProduct η (𝟭 E) E₁'.ι E₂'.ι E₃'.ι (η ⋙ E₃'.ι))
    (h₁ : LinearBraidedEquivalence.Over ℂ E₁.ι E₁'.ι) (h₃ : LinearBraidedEquivalence.Over ℂ E₃.ι E₃'.ι) :
    LinearBraidedEquivalence.Over ℂ E₂.ι E₂'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h
  exact h.isEquivalentExtension_right E₃.isMinimalExtension h' h₁ h₃

/-- Division is possible. -/
theorem exists_division (hη : IsBraidedFusionOver ℂ η) (E₁ E₃ : MinimalExtension C) :
    ∃ E₂ : MinimalExtension E, IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) := by
  obtain ⟨_, _, _, _, _, _, hη⟩ := hη
  exact IsRelativeProduct.exists_right hη.symm E₁.isMinimalExtension E₃.isMinimalExtension

end Facts

/-- **The relative product as a relation on classes**: some extensions in the classes `x` and `g`
have a relative product in the class `y`. -/
def productRel (η : E ⥤ C) [η.Braided] (x : MinimalMext C) (g : MinimalMext E)
    (y : MinimalMext C) : Prop :=
  ∃ (E₁ E₃ : MinimalExtension C) (E₂ : MinimalExtension E), Quot.mk _ E₁ = x ∧ Quot.mk _ E₂ = g ∧
    Quot.mk _ E₃ = y ∧ IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι)

section Rel

variable (hη : IsBraidedFusionOver ℂ η)

include hη

/-- A class of extensions of `C` and one of extensions of `E` have exactly one product. -/
theorem existsUnique_productRel (x : MinimalMext C) (g : MinimalMext E) :
    ∃! y, productRel η x g y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction g using Quot.ind with | _ E₂ => ?_
  obtain ⟨E₃, h⟩ := exists_isRelativeProduct hη E₁ E₂
  refine ⟨Quot.mk _ E₃, ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨E₁', E₃', E₂', h₁, h₂, rfl, h'⟩
  exact MinimalMext.mk_eq_iff.2 (isEquivalentExtension_product h' h (MinimalMext.mk_eq_iff.1 h₁)
    (MinimalMext.mk_eq_iff.1 h₂))

/-- Two classes of extensions of `C` have exactly one quotient. -/
theorem existsUnique_productRel_div (x y : MinimalMext C) :
    ∃! g : MinimalMext E, productRel η x g y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction y using Quot.ind with | _ E₃ => ?_
  obtain ⟨E₂, h⟩ := exists_division hη E₁ E₃
  refine ⟨Quot.mk _ E₂, ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨E₁', E₃', E₂', h₁, rfl, h₃, h'⟩
  exact MinimalMext.mk_eq_iff.2 (isEquivalentExtension_division h' h
    (MinimalMext.mk_eq_iff.1 h₁) (MinimalMext.mk_eq_iff.1 h₃))

end Rel

end MinimalExtension

end CatLib.TensorCategory
