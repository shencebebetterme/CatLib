/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Morita
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section
universe w u u₁ u₂ u₃ v₁

open CategoryTheory MonoidalCategory Limits Opposite Bicategory

namespace CategoryTheory

attribute [local instance] Bimod.monBicategory

/-- The Morita 2-category `ALG_K` of a commutative ring `K`: its objects are the `K`-algebras, a
1-cell `A ⟶ B` is an `(A, B)`-bimodule on which `K` acts equally from both sides, a 2-cell is a map
of bimodules, and `M ≫ N` is the relative tensor product `M ⊗_B N`.  It is the full sub-bicategory
of Mathlib's bicategory `Bimod.monBicategory` of monoids and bimodules in `K`-modules on the
`K`-algebras; the product `⊗_K` of algebras is `MoritaAlg.tensorObj`.

See more: bdsv-modular-categories-bordism p.57
Convention: bimodules, their maps and `⊗_B` are those of Mathlib's `Bimod`; the monoidal product `⊗_K` on algebras, bimodules and maps is `MoritaAlg.tensorObj`, `MoritaAlg.tensorHom` and `MoritaAlg.tensorHom₂`, the other declarations of the same passage. -/
abbrev MoritaAlg (K : Type u) [CommRing K] : Type (u + 1) :=
  letI : Bicategory (Mon (ModuleCat.{u} K)) := Bimod.monBicategory
  InducedBicategory (Mon (ModuleCat.{u} K)) ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj

/-- The bicategory structure of `ALG_K`, induced from `Bimod.monBicategory`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition A.1.
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
noncomputable instance MoritaAlg.bicategory (K : Type u) [CommRing K] : Bicategory (MoritaAlg K) :=
  InducedBicategory.bicategory

variable (k : Type w) [CommRing k]

namespace MoritaAlg

variable {K : Type u} [Field K]

/-- A `K`-algebra `A` as an object of `ALG_K`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
abbrev of {K : Type u} [CommRing K] (A : AlgCat.{u} K) : MoritaAlg K := A

end MoritaAlg

end CategoryTheory
