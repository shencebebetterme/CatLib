/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.FurtherTheorems.RelativeProduct.Associativity
public import Canon.Lemmas.ModularExtension.Relative.Product
public import Canon.Lemmas.ModularExtension.Relative.ProductExists
public import Canon.Lemmas.Semisimple.BiadditiveExtension

@[expose] public section
/-! # The minimal extensions over a symmetric fusion category form a group and torsors -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FurtherTheorems StandardForms.GaloisSignature

universe v u w u₁

namespace TensorCat

/-- Minimal extensions have the same class exactly when they are equivalent. -/
theorem MinimalMext.mk_eq_iff {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {E₁ E₂ : MinimalExtension B} :
    (Quot.mk _ E₁ : MinimalMext B) = Quot.mk _ E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  have h : Equivalence fun E₁ E₂ : MinimalExtension B => IsEquivalentExtension E₁.ι E₂.ι :=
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
    (h₁ : IsEquivalentExtension E₁.ι E₁'.ι) (h₂ : IsEquivalentExtension E₂.ι E₂'.ι) :
    IsEquivalentExtension E₃.ι E₃'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h
  exact h.isEquivalentExtension E₃'.isMinimalExtension h' h₁ h₂

/-- Division is well defined. -/
theorem isEquivalentExtension_division
    (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι))
    (h' : IsRelativeProduct η (𝟭 E) E₁'.ι E₂'.ι E₃'.ι (η ⋙ E₃'.ι))
    (h₁ : IsEquivalentExtension E₁.ι E₁'.ι) (h₃ : IsEquivalentExtension E₃.ι E₃'.ι) :
    IsEquivalentExtension E₂.ι E₂'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h
  exact h.isEquivalentExtension_right E₃.isMinimalExtension h' h₁ h₃

/-- Division is possible. -/
theorem exists_division (hη : IsBraidedFusionOver ℂ η) (E₁ E₃ : MinimalExtension C) :
    ∃ E₂ : MinimalExtension E, IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) := by
  obtain ⟨_, _, _, _, _, _, hη⟩ := hη
  exact IsRelativeProduct.exists_right hη.symm E₁.isMinimalExtension E₃.isMinimalExtension

/-- The relative product is associative. -/
theorem isEquivalentExtension_assoc {E₁ E₁₂ Z Z' : MinimalExtension C}
    {E₂ E₃ E₂₃ : MinimalExtension E}
    (h₁ : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₁₂.ι (η ⋙ E₁₂.ι))
    (h₂ : IsRelativeProduct η (𝟭 E) E₁₂.ι E₃.ι Z.ι (η ⋙ Z.ι))
    (h₃ : IsRelativeProduct (𝟭 E) (𝟭 E) E₂.ι E₃.ι E₂₃.ι (𝟭 E ⋙ E₂₃.ι))
    (h₄ : IsRelativeProduct η (𝟭 E) E₁.ι E₂₃.ι Z'.ι (η ⋙ Z'.ι)) :
    IsEquivalentExtension Z.ι Z'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h₁
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := E)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  exact FurtherTheorems.RelativeProduct.isEquivalentExtension_assoc h₁ h₂ h₃ h₄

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

/-- The relative product of classes is associative. -/
theorem productRel_assoc {x y z : MinimalMext C} {g h k : MinimalMext E}
    (h₁ : productRel η x g y) (h₂ : productRel η y h z) (h₃ : productRel (𝟭 E) g h k) :
    productRel η x k z := by
  have hE : IsFusion ℂ E := hη.isFusion_base
  have h0 : IsBraidedFusionOver ℂ (𝟭 E) := isBraidedFusionOver_id E
  induction x using Quot.ind with | _ E₁ => ?_
  induction g using Quot.ind with | _ E₂ => ?_
  induction h using Quot.ind with | _ E₃ => ?_
  obtain ⟨E₁₂, r₁⟩ := exists_isRelativeProduct hη E₁ E₂
  obtain ⟨Z, r₂⟩ := exists_isRelativeProduct hη E₁₂ E₃
  obtain ⟨E₂₃, r₃⟩ := exists_isRelativeProduct h0 E₂ E₃
  obtain ⟨Z', r₄⟩ := exists_isRelativeProduct hη E₁ E₂₃
  obtain rfl := (existsUnique_productRel hη _ _).unique h₁ ⟨E₁, E₁₂, E₂, rfl, rfl, rfl, r₁⟩
  obtain rfl := (existsUnique_productRel hη _ _).unique h₂ ⟨E₁₂, Z, E₃, rfl, rfl, rfl, r₂⟩
  obtain rfl := (existsUnique_productRel h0 _ _).unique h₃ ⟨E₂, E₂₃, E₃, rfl, rfl, rfl, r₃⟩
  exact ⟨E₁, Z', E₂₃, rfl, rfl,
    (MinimalMext.mk_eq_iff.2 (isEquivalentExtension_assoc r₁ r₂ r₃ r₄)).symm, r₄⟩

end Rel

end MinimalExtension

end TensorCat
