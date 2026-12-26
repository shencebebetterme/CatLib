/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Minimal.Classes
public import CatLib.FusionCategory.ModularExtension.Minimal.Model

@[expose] public section
open CatLib
/-! # The classes of minimal extensions of a slightly degenerate category as a torsor -/

universe u u₁ u₂ u₃

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Limits

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A slightly degenerate category has an embedding of super vector spaces onto its Müger
centre. -/
theorem IsSlightlyDegenerate.exists_embedding_sVec [AdmitsFusion ℂ C]
    (h : IsSlightlyDegenerate ℂ C) :
    ∃ (η : SVec.1 ⥤ C) (_ : η.Braided), η.Additive ∧ η.Linear ℂ ∧ η.Full ∧ η.Faithful ∧
      mugerCenter C = η.essImage :=
  SVec.exists_embedding_of_isBraidedEquivalent (h.trans VecG.isBraidedEquivalent_sVec)

end CatLib.TensorCategory
