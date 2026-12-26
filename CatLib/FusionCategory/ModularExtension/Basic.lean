/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.TensorCategory.Functor.Equivalence
public import CatLib.TensorCategory.Modular
public import CatLib.Models.SuperVectorSpaces
public import CatLib.FusionCategory.Unitarity.Linear
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono

@[expose] public section
open CatLib
/-! # Super-modular categories and their minimal modular extensions -/

universe v v₁ v₂ u u₁ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

def IsSuperModular (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B] [AdmitsFusion ℂ B]
    [DaggerCategory B] [DaggerLinear B] [IsUnitaryBraidedFusion B] (θ : 𝟭 B ≅ 𝟭 B) : Prop :=
  IsPremodular ℂ θ ∧
    (∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ)) ∧
    IsBraidedEquivalent ℂ (mugerCenter B).FullSubcategory (SVec ℂ)

/-- A braided monoidal functor `ι : B ⥤ M` is a **minimal non-degenerate extension** of the
braided category `B`, for short a minimal extension, when `M` is a non-degenerate braided fusion
category over `ℂ`, that is, a fusion category with trivial Müger centre, when `ι` is a
`ℂ`-linear braided full embedding, and when the objects of `M` that centralize the image of
the Müger centre `Z₂(B)` are exactly those isomorphic to the image of an object of `B`.

This is the notion that is left of a modular extension when unitarity is dropped from both
categories: neither a dagger nor a twist or spherical structure is asked of `B` or of `M`.  The
unitary notion, with a unitary modular category as target, is `CatLib.TensorCategory.ModularExtension`.
For a slightly degenerate `B` the Müger centre is super vector spaces, and the centralizer of
`B` in `M` is then the image of super vector spaces.

Convention: the braided fusion case of Definition 2.3, not the super-modular one; so, as in Remark 4.2 on unitarity, `B` and `M` carry no dagger, twist or spherical structure. Over `ℂ`, for any `B`, with `E = Z₂(B)`: the condition `E′|M = B` is equivalent to `B′|M = E` for fusion `B`.

See more: jones-morrison-nikshych-rowell-g-crossed p.2
See more: lan-kong-wen-modular-extensions p.14 -/
structure IsMinimalExtension {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] (ι : B ⥤ M) [ι.Braided] : Prop where
  isFusion : AdmitsFusion ℂ M
  hasTrivialMugerCenter : HasTrivialMugerCenter M
  additive : ι.Additive
  linear : ι.Linear ℂ
  full : ι.Full
  faithful : ι.Faithful
  centralizer_map_mugerCenter : braidedCentralizer ((mugerCenter B).map ι) = ι.essImage

/-- A modular extension of a braided `ℂ`-linear monoidal category `B`, also called a minimal
modular extension: a unitary modular category `M` with a braided monoidal functor
`ι : B ⥤ M` that is a minimal extension of `B`.  So `ι` is a braided full embedding, and the
centralizer in `M` of the image of the Müger centre of `B` is the image of `B`.

Convention: `B` may be any braided `ℂ`-linear monoidal category (the source takes a unitary braided fusion category); `M` lives in the universes of `B`.

See more: lan-kong-wen-modular-extensions p.15 -/
structure ModularExtension (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] where
  /-- The objects of the extension `M`. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear ℂ carrier]
  [monoidalCategory : MonoidalCategory carrier]
  [braidedCategory : BraidedCategory carrier]
  [isFusion : AdmitsFusion ℂ carrier]
  [daggerCategory : DaggerCategory carrier]
  [daggerLinear : DaggerLinear carrier]
  [isUnitaryModular : IsUnitaryModular carrier]
  /-- The embedding of `B` in the extension. -/
  ι : B ⥤ carrier
  [braided : ι.Braided]
  isMinimalExtension : IsMinimalExtension ι

namespace ModularExtension

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] (E : ModularExtension B)

instance : Category.{v} E.carrier := E.category

instance : Preadditive E.carrier := E.preadditive

instance : Linear ℂ E.carrier := E.linear

instance : MonoidalCategory E.carrier := E.monoidalCategory

instance : BraidedCategory E.carrier := E.braidedCategory

end ModularExtension

end CatLib.TensorCategory
