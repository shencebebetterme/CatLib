/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.GlobalDim.Properties
public import CatLib.TensorCategory.SlightlyDegenerate

@[expose] public section
open CatLib
/-!
# Minimal modular extensions of a slightly degenerate braided fusion category

A braided fusion category `C` over the complex numbers is slightly degenerate when its Müger
centre is the category of super vector spaces.  A minimal modular extension of such a `C` is a
braided fusion category `M` with trivial Müger centre that contains `C` as a braided fusion
subcategory and has twice the global dimension of `C`.

## Main definition

* `CatLib.TensorCategory.IsMinimalModularExtension ι`: the braided functor `ι : C ⥤ M` between braided
  fusion categories is a minimal modular extension of the slightly degenerate category `C`.
-/

universe v₁ v₂ u₁ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- A braided monoidal functor `ι : C ⥤ M` between braided fusion categories over the complex
numbers is a minimal modular extension of `C` when `C` is slightly degenerate, that is its
Müger centre is the category of super vector spaces, `M` has trivial Müger centre, `ι` is an
inclusion of braided fusion categories, and the global dimension of `M` is twice the global
dimension of `C`.

Convention: an inclusion of braided fusion categories is a braided monoidal functor that is `ℂ`-linear, full and faithful; the centre of the larger category is its Müger centre, and the total dimension is the global dimension `CatLib.TensorCategory.globalDim`, which does not depend on the duals chosen.

See more: johnson-freyd-classification-topological-orders p.27
See more: lan-kong-wen-modular-extensions p.15
See more: johnson-freyd-classification-topological-orders p.27 -/
structure IsMinimalModularExtension {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [AdmitsFusion ℂ C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] [AdmitsFusion ℂ M]
    (ι : C ⥤ M) [ι.Braided] : Prop where
  isSlightlyDegenerate : IsSlightlyDegenerate ℂ C
  hasTrivialMugerCenter : HasTrivialMugerCenter M
  additive : ι.Additive
  linear : ι.Linear ℂ
  full : ι.Full
  faithful : ι.Faithful
  globalDim_eq : globalDim ℂ M = 2 * globalDim ℂ C

end CatLib.TensorCategory
