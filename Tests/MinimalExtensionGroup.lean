/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:35:04 +08:00
-/
import CatLib.FusionCategory.ModularExtension.Relative.Group

/-! # Relative products on marked classes over a symmetric fusion category -/

open CatLib CategoryTheory CatLib.TensorCategory CatLib.FusionCategory

universe u v w
variable {E : Type w} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [AdmitsFusion ℂ C]

-- Division and multiplication are inverse even without a chosen extension of E.
example (x y : MinimalMext E) :
    MinimalExtension.productEquiv (MugerCenterEmbedding.id ℂ E) x (x⁻¹ * y) = y := by
  rw [MinimalExtension.productEquiv_id, mul_inv_cancel_left]

-- The marking can be specified independently of the class being translated.
example (s : MugerCenterEmbedding ℂ E C) (x y : MinimalMext C) :
    letI := MinimalExtension.relativeAction s
    ∃! g : MinimalMext E, g • x = y :=
  MinimalExtension.existsUnique_smul_eq s x y

example (s : MugerCenterEmbedding ℂ E C) (M : MinimalExtension C) (N : MinimalExtension E) :
    letI := MinimalExtension.relativeAction s
    ∃ P : MinimalExtension C,
      IsRelativeProduct s.F (𝟭 E) M.ι N.ι P.ι (s.F ⋙ P.ι) ∧ N.cls • M.cls = P.cls := by
  obtain ⟨P, h⟩ := exists_isRelativeProduct s M N
  exact ⟨P, h, MinimalExtension.smul_eq_of_isRelativeProduct s h⟩

#print axioms CatLib.TensorCategory.MinimalExtension.mul_eq_of_isRelativeProduct
#print axioms CatLib.TensorCategory.MinimalExtension.relativeTorsor
