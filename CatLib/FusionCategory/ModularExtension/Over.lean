/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.MugerCenterEmbedding
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
/-! # Fusion categories and braided fusion categories over a symmetric fusion category -/

universe w v v₁ u u₁

namespace CatLib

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

section
variable {k E C : Type*} [Field k] [Category* E] [Category* C]
    [MonoidalCategory E] [SymmetricCategory E] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive E] [Linear k E] [Preadditive C] [Linear k C]

/-- Read a marked center as a statement about its underlying functor. -/
theorem MugerCenterEmbedding.isBraidedFusionOver (s : MugerCenterEmbedding k E C)
    [AdmitsFusion k E] [AdmitsFusion k C] : IsBraidedFusionOver k s.F :=
  ⟨inferInstance, inferInstance, s.additive, s.linear, s.ff.full, s.ff.faithful, s.essImage_eq⟩

/-- Recover the marking without changing the functor or its braiding. -/
noncomputable def IsBraidedFusionOver.embedding {F : E ⥤ C} [F.Braided]
    (h : IsBraidedFusionOver k F) : MugerCenterEmbedding k E C := by
  have := h.full
  have := h.faithful
  exact {
    F := F
    additive := h.additive
    linear := h.linear
    ff := Functor.FullyFaithful.ofFullyFaithful F
    transparent := fun W => by rw [h.essImage_eq, mugerCenter_iff] }

end
end CatLib
