/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Basic
public import CatLib.FusionCategory.ModularExtension.EquivalentExtension

@[expose] public section
open CatLib
/-! # Classes of minimal non-degenerate extensions -/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- A minimal non-degenerate extension of a braided `ℂ`-linear monoidal category `B`, with all
its data: a braided fusion category `M` over `ℂ` with trivial Müger centre and a braided
functor `ι : B ⥤ M` that is a minimal extension, so a `ℂ`-linear full embedding for which the
objects of `M` centralizing the image of the Müger centre of `B` are those of the image of `B`.
There is no dagger, twist or spherical structure: the unitary notion is
`CatLib.TensorCategory.ModularExtension`.

Convention: `B` may be any braided `ℂ`-linear monoidal category, a braided fusion category in the sources, for which the centralizer condition is the one that the objects centralizing the image of `B` are those of the image of its Müger centre; `M` lives in the universes of `B`.

See more: lan-kong-wen-modular-extensions p.14
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.2 -/
structure MinimalExtension (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] where
  /-- The objects of the extension `M`. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear ℂ carrier]
  [monoidalCategory : MonoidalCategory carrier]
  [braidedCategory : BraidedCategory carrier]
  /-- The embedding of `B` in the extension. -/
  ι : B ⥤ carrier
  [braided : ι.Braided]
  isMinimalExtension : IsMinimalExtension ι

namespace MinimalExtension

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] (E : MinimalExtension B)

instance : Category.{v} E.carrier := E.category

instance : Preadditive E.carrier := E.preadditive

instance : Linear ℂ E.carrier := E.linear

instance : MonoidalCategory E.carrier := E.monoidalCategory

instance : BraidedCategory E.carrier := E.braidedCategory

instance : E.ι.Braided := E.braided

instance : AdmitsFusion ℂ E.carrier := E.isMinimalExtension.isFusion

instance : E.ι.Additive := E.isMinimalExtension.additive

instance : E.ι.Linear ℂ := E.isMinimalExtension.linear

instance : E.ι.Full := E.isMinimalExtension.full

instance : E.ι.Faithful := E.isMinimalExtension.faithful

end MinimalExtension

/-- The set of equivalence classes of the minimal non-degenerate extensions of `B`: the
quotient of `CatLib.TensorCategory.MinimalExtension B` by the relation that makes `(M, ι)` and `(M', ι')`
equivalent when there are a `ℂ`-linear braided monoidal equivalence `F : M ⥤ M'` and a monoidal
natural isomorphism `ι ⋙ F ≅ ι'`, the relation `CatLib.TensorCategory.IsEquivalentExtension`.

Convention: `B` may be any braided `ℂ`-linear monoidal category, a braided fusion category in the source; representatives live in the universes of `B`, and no unitarity is asked of them or of the equivalences, as in the source's non-unitary case.

See more: lan-kong-wen-modular-extensions p.15
See more: lan-kong-wen-modular-extensions p.14 -/
def MinimalMext (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] : Type (max (u + 1) (v + 1)) :=
  Quot fun E₁ E₂ : MinimalExtension B => IsEquivalentExtension E₁.ι E₂.ι

end CatLib.TensorCategory
