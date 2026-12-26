/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
open CatLib
/-! # Fusion categories and braided fusion categories over a symmetric fusion category -/

universe w v v₁ u u₁

namespace StandardForms.GaloisSignature

open CategoryTheory MonoidalCategory CatLib.TensorCategory

/-- The braided functor `e` from the symmetric fusion category `E` makes `C` a braided fusion
category over `E`, in full a non-degenerate braided fusion category over `E`: both are fusion
categories over `k` and `e` is an additive, `k`-linear, full and faithful functor whose image is
the Müger centre of `C`, so that it is a braided equivalence of `E` with the Müger centre.

Convention: tensor functors are `k`-linear; an equivalence with the Müger centre is given as a full and faithful functor to `C` whose essential image is that centre; the field is arbitrary, where the source has `ℂ`.

See more: nrwz-higher-central-charges p.11 -/
structure IsBraidedFusionOver (k : Type w) [Field k] {E : Type u₁} [Category.{v₁} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (e : E ⥤ C) [e.Braided] : Prop where
  /-- The base `E` is a fusion category. -/
  isFusion_base : AdmitsFusion k E
  /-- The category `C` is a fusion category. -/
  isFusion : AdmitsFusion k C
  /-- The functor is additive. -/
  additive : e.Additive
  /-- The functor is linear. -/
  linear : e.Linear k
  /-- The functor is full. -/
  full : e.Full
  /-- The functor is faithful. -/
  faithful : e.Faithful
  /-- The image of `E` is the Müger centre. -/
  essImage_eq : e.essImage = mugerCenter C

end StandardForms.GaloisSignature
