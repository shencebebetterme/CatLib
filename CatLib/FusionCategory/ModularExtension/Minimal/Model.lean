/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.BraidedEquivalence.Over
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.TensorCategory.Center.Transport
public import CatLib.TensorCategory.RankFiniteness.Transport
public import CatLib.FusionCategory.BraidedResize
public import CatLib.FusionCategory.ModularExtension.MinimalClasses
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.ProdBraided

@[expose] public section
/-!
# Minimal extensions in any universe

A linear braided equivalence places both objects and morphisms of the
target in the universes of the base, preserving the specified embedding.
-/

universe v u u₂ v₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- Resize a minimal extension over the base, including its morphism universe. -/
theorem IsMinimalExtension.exists_minimalExtension_isEquivalentExtension {B : Type u}
    [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] {ι : B ⥤ M} [ι.Braided] (h : IsMinimalExtension ι) :
    ∃ E : MinimalExtension B, LinearBraidedEquivalence.Over ℂ E.ι ι := by
  let := h.isFusion
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := M)).some
  let := AdmitsFusion.withDuals ℂ M
  obtain ⟨D,c,f,⟨e⟩⟩ := BraidedFusionCategory.exists_model_in_universes.{u,v} ℂ M
  let F := e.symm.equiv.functor
  exact ⟨MinimalExtension.ofFunctor (ι ⋙ F) (h.comp_equivalence F),
    (LinearBraidedEquivalence.Over.comp_equivalence (k := ℂ) ι F).symm⟩

end CatLib.TensorCategory
