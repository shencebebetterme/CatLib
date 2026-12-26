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
open CatLib.FusionCategory

universe v u w u₁

namespace CatLib.TensorCategory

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

/-- Division is possible for any marking of the symmetric base. -/
theorem exists_division [AdmitsFusion ℂ E] [AdmitsFusion ℂ C]
    (s : MugerCenterEmbedding ℂ E C) (E₁ E₃ : MinimalExtension C) :
    ∃ E₂ : MinimalExtension E, IsRelativeProduct s.F (𝟭 E) E₁.ι E₂.ι E₃.ι (s.F ⋙ E₃.ι) := by
  have := s.ff.full
  have := s.ff.faithful
  exact IsRelativeProduct.exists_right s.essImage_eq.symm E₁.isMinimalExtension E₃.isMinimalExtension

end Facts

/-- **The relative product as a relation on classes**: some extensions in the classes `x` and `g`
have a relative product in the class `y`. -/
def productRel (s : MugerCenterEmbedding ℂ E C) (x : MinimalMext C) (g : MinimalMext E)
    (y : MinimalMext C) : Prop :=
  ∃ (E₁ E₃ : MinimalExtension C) (E₂ : MinimalExtension E), Quotient.mk _ E₁ = x ∧ Quotient.mk _ E₂ = g ∧
    Quotient.mk _ E₃ = y ∧ IsRelativeProduct s.F (𝟭 E) E₁.ι E₂.ι E₃.ι (s.F ⋙ E₃.ι)

section Rel

variable [AdmitsFusion ℂ E] [AdmitsFusion ℂ C] (s : MugerCenterEmbedding ℂ E C)

/-- A class of extensions of `C` and one of extensions of `E` have exactly one product. -/
theorem existsUnique_productRel (x : MinimalMext C) (g : MinimalMext E) :
    ∃! y, productRel s x g y := by
  induction x using Quotient.ind with | _ E₁ => ?_
  induction g using Quotient.ind with | _ E₂ => ?_
  obtain ⟨E₃, h⟩ := exists_isRelativeProduct s E₁ E₂
  refine ⟨Quotient.mk _ E₃, ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨E₁', E₃', E₂', h₁, h₂, rfl, h'⟩
  exact MinimalMext.mk_eq_iff.2 (isEquivalentExtension_product h' h (MinimalMext.mk_eq_iff.1 h₁)
    (MinimalMext.mk_eq_iff.1 h₂))

/-- Two classes of extensions of `C` have exactly one quotient. -/
theorem existsUnique_productRel_div (x y : MinimalMext C) :
    ∃! g : MinimalMext E, productRel s x g y := by
  induction x using Quotient.ind with | _ E₁ => ?_
  induction y using Quotient.ind with | _ E₃ => ?_
  obtain ⟨E₂, h⟩ := exists_division s E₁ E₃
  refine ⟨Quotient.mk _ E₂, ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨E₁', E₃', E₂', h₁, rfl, h₃, h'⟩
  exact MinimalMext.mk_eq_iff.2 (isEquivalentExtension_division h' h
    (MinimalMext.mk_eq_iff.1 h₁) (MinimalMext.mk_eq_iff.1 h₃))

/-- Fixing one extension identifies all other extensions of the same category
with the extensions of the symmetric base. Its inverse is relative division. -/
noncomputable def productEquiv (x : MinimalMext C) : MinimalMext E ≃ MinimalMext C where
  toFun g := (existsUnique_productRel s x g).exists.choose
  invFun y := (existsUnique_productRel_div s x y).exists.choose
  left_inv g := by
    let h := existsUnique_productRel s x g
    let h' := existsUnique_productRel_div s x h.exists.choose
    exact h'.unique h'.exists.choose_spec h.exists.choose_spec
  right_inv y := by
    let h := existsUnique_productRel_div s x y
    let h' := existsUnique_productRel s x h.exists.choose
    exact h'.unique h'.exists.choose_spec h.exists.choose_spec

theorem productEquiv_apply_iff (x : MinimalMext C) (g : MinimalMext E) (y : MinimalMext C) :
    productEquiv s x g = y ↔ productRel s x g y :=
  ⟨fun h => h ▸ (existsUnique_productRel s x g).exists.choose_spec,
    (existsUnique_productRel s x g).unique (existsUnique_productRel s x g).exists.choose_spec⟩

end Rel

end MinimalExtension

end CatLib.TensorCategory
