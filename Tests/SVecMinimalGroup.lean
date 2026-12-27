/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:34:42 +08:00
-/
import CatLib.FusionCategory.ModularExtension.Minimal.SVecGroup

/-! # Relative products, the identity and the sixteen classes over super vector spaces -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.TensorCategory.MinimalExtension

noncomputable section
section
universe v
-- The two legs need not have the same marking, and the target need not
-- have been supplied with a fusion structure.
example {E C Z : Type*}
    [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E] [SymmetricCategory E]
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z]
    {η : E ⥤ C} [η.Braided] (M : MinimalExtension C) (N : MinimalExtension E)
    {j : C ⥤ Z} [j.Braided] {l : E ⥤ Z} [l.Braided]
    (h : FusionCategory.IsRelativeProduct η (𝟭 E) M.ι N.ι j l) : IsMinimalExtension j :=
  h.isMinimalExtension
end

variable (A B : MinimalExtension (SVec ℂ))

-- The output is minimal even if only its braided linear structure is given.
example {Z : Type 1} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
    [BraidedCategory Z] (j : SVec ℂ ⥤ Z) [j.Braided]
    (h : IsRelativeProductOverSVec A.ι B.ι j) : IsMinimalExtension j :=
  h.isMinimalExtension

example : ∃ R : MinimalExtension (SVec ℂ),
    IsRelativeProductOverSVec A.ι B.ι R.ι ∧ A.cls * B.cls = R.cls :=
  exists_product_overSVec A B

-- The law holds for any representatives and any relative product.
example (x y : MinimalMext (SVec ℂ)) (R : MinimalExtension (SVec ℂ))
    (hx : A.cls = x) (hy : B.cls = y) (h : IsRelativeProductOverSVec A.ι B.ι R.ι) :
    x * y = R.cls := by
  rw [← hx, ← hy]
  exact mul_eq_of_product_overSVec h

example : CategoryTheory.Center.IsInherited ℂ (SVec ℂ) ∧
    IsMinimalExtension (Center.ofBraided (SVec ℂ)) ∧
      ∀ R : MinimalExtension (SVec ℂ),
        LinearBraidedEquivalence.Over ℂ (Center.ofBraided (SVec ℂ)) R.ι → R.cls = 1 :=
  ⟨CategoryTheory.Center.isInherited ℂ (SVec ℂ), Sixteen.isMinimalExtension_ofBraided_sVec,
    fun R => (cls_eq_one_iff R).mpr⟩

example : MinimalMext (SVec ℂ) ≃* Multiplicative (ZMod 16) := cyclicEquiv

example : invariantRootEquiv (A.cls * B.cls) = A.invariantRoot * B.invariantRoot := by
  rw [map_mul, invariantRootEquiv_cls, invariantRootEquiv_cls]

#print axioms FusionCategory.IsRelativeProduct.isMinimalExtension
#print axioms IsRelativeProductOverSVec.isMinimalExtension
#print axioms exists_product_overSVec
#print axioms mul_eq_of_product_overSVec
#print axioms cls_eq_one_iff
#print axioms cyclicEquiv
