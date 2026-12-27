/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The transport along a natural isomorphism adapts quantum-topology 4934c65,
Lemmas/ModularExtension/Basic.lean.
-/
module

public import CatLib.FusionCategory.ModularExtension.Relative.Product
public import CatLib.FusionCategory.ModularExtension.Relative.ProductExists

/-! # Minimality of relative products

The second factor is an extension of the symmetric base. A relative product
with this factor is minimal, even when the proposed target is specified only
as a braided linear category. Compare it with a minimal representative by
uniqueness of the relative product and transport the marking.
-/

public section
namespace CatLib
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
universe v

section Transport
variable {B M N : Type*}
    [Category* B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    [Category* M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    [Category* N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N] [BraidedCategory N]
    {ι : B ⥤ M} [ι.Braided] {j : B ⥤ N} [j.Braided]

/-- A natural isomorphism leaves both essential images in the centralizer
criterion unchanged. -/
theorem TensorCategory.IsMinimalExtension.of_iso {ι' : B ⥤ M} [ι'.Braided]
    (h : IsMinimalExtension ι) (e : ι ≅ ι') : IsMinimalExtension ι' := by
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  refine ⟨h.isFusion, h.hasTrivialMugerCenter, Functor.additive_of_iso e,
    Functor.linear_of_iso ℂ e, Functor.Full.of_iso e, Functor.Faithful.of_iso e, ?_⟩
  have eq : (mugerCenter B).map ι' = (mugerCenter B).map ι := by
    ext Y
    constructor
    · rintro ⟨X, hX, ⟨i⟩⟩
      exact ⟨X, hX, ⟨e.app X ≪≫ i⟩⟩
    · rintro ⟨X, hX, ⟨i⟩⟩
      exact ⟨X, hX, ⟨(e.app X).symm ≪≫ i⟩⟩
  rw [eq, h.centralizer_map_mugerCenter, Functor.essImage_eq_of_natIso e]

/-- An equivalence preserving the marked subcategory transports minimality. -/
theorem TensorCategory.IsMinimalExtension.of_equivalence (h : IsMinimalExtension ι)
    (e : LinearBraidedEquivalence.Over ℂ ι j) : IsMinimalExtension j := by
  obtain ⟨F, _, _, _, _, a, _⟩ := LinearBraidedEquivalence.Over.iff_exists_functor.mp e
  exact (h.comp_equivalence F).of_iso a

end Transport

/-- For an extension of the symmetric base in the second factor, the first
leg of any relative product is a minimal extension of the first base. -/
theorem FusionCategory.IsRelativeProduct.isMinimalExtension
    {E C M N Z : Type*}
    [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E] [SymmetricCategory E]
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N] [BraidedCategory N]
    [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z]
    {η : E ⥤ C} [η.Braided] {ι : C ⥤ M} [ι.Braided] {κ : E ⥤ N} [κ.Braided]
    {j : C ⥤ Z} [j.Braided] {l : E ⥤ Z} [l.Braided]
    (h : FusionCategory.IsRelativeProduct η (𝟭 E) ι κ j l) : IsMinimalExtension j := by
  obtain ⟨s, _, p, q, _⟩ := id h
  have := s.isFusion_base
  have := s.isFusion
  have := s.additive
  have := s.linear
  have := s.full
  have := s.faithful
  obtain ⟨A,a⟩ := p.exists_minimalExtension_isEquivalentExtension
  obtain ⟨B,b⟩ := q.exists_minimalExtension_isEquivalentExtension
  obtain ⟨R,r⟩ := FusionCategory.exists_isRelativeProduct s.embedding A B
  exact R.isMinimalExtension.of_equivalence
    (h.isEquivalentExtension R.isMinimalExtension r a.symm b.symm).symm

end CatLib
