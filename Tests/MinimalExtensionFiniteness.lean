/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:29:47 +08:00
-/
import CatLib.FusionCategory.ModularExtension.FiniteClasses

/-! # Finiteness over a fixed braided fusion category -/

open CategoryTheory CatLib CatLib.TensorCategory

-- Representatives retain the monoidal comparison over the base.
example (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [AdmitsFusion ℂ C] :
    ∃ T : Finset (MinimalExtension C), ∀ M : MinimalExtension C, ∃ N ∈ T,
      LinearBraidedEquivalence.Over ℂ N.ι M.ι :=
  (finite_quotient_iff_finite_representatives (MinimalExtension.setoid C)).mp
    (finite_minimalMext C)

-- The symmetric case used by the relative product requires no choice of duals.
example (E : Type*) [Category* E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
    [SymmetricCategory E] [AdmitsFusion ℂ E] : Finite (MinimalMext E) :=
  finite_minimalMext E

#print axioms CatLib.TensorCategory.finite_minimalMext
