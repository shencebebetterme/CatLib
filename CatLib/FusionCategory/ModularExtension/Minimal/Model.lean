/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.BraidedEquivalence.Over
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.TensorCategory.Center.Transport
public import CatLib.TensorCategory.RankFiniteness.Transport
public import CatLib.TensorCategory.SmallModel.Laws
public import CatLib.FusionCategory.ModularExtension.MinimalClasses
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.ProdBraided

@[expose] public section
/-!
# Minimal extensions in any universe

A minimal extension of `B` whose objects form a type of any universe is equivalent to one whose
objects lie in the universe of those of `B`, a member of `CatLib.TensorCategory.MinimalExtension B`.
-/

universe v u u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- A minimal extension with objects in any universe is equivalent to a
`CatLib.TensorCategory.MinimalExtension`. -/
theorem IsMinimalExtension.exists_minimalExtension_isEquivalentExtension {B : Type u}
    [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] {ι : B ⥤ M} [ι.Braided] (h : IsMinimalExtension ι) :
    ∃ E : MinimalExtension B, LinearBraidedEquivalence.Over ℂ E.ι ι := by
  have := h.isFusion
  obtain ⟨D, iD, iP, iL, iM, hF, G, hGm, hGt, hGe⟩ :=
    exists_small_isFusion_isTensorEquivalent.{0, v, u} ℂ M
  let _ : BraidedCategory D := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  let a : D ≌ M := G.asEquivalence
  let _ : a.functor.Braided := ‹G.Braided›
  let _ : a.inverse.Braided := CatLib.inverseBraided a
  have : a.functor.Additive := hGt.additive
  have : a.functor.Linear ℂ := hGt.linear
  exact ⟨MinimalExtension.ofFunctor (ι ⋙ a.inverse) (h.comp_equivalence a.inverse),
    (LinearBraidedEquivalence.Over.comp_equivalence (k := ℂ) ι a.inverse).symm⟩

end CatLib.TensorCategory
