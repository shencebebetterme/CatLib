/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.MorphismProperty.WeaklySaturated
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic

@[expose] public section
universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open scoped MonoidalCategory.ExternalProduct

/-- A *bisimplicial set* (simplicial space): a presheaf on `Δ × Δ`, with `X_{m,n}` its value at
`(op ⦋m⦌, op ⦋n⦌)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.1.15.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.1.8; Weibel, The
K-book, Chapter IV.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Catalogue: ht-def-simplicial-space. -/
abbrev BisSet : Type (u + 1) := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u

namespace BisSet

/-- The diagonal `δ* = diag`: `diag(X)_n = X_{n,n}`, precomposition with `δ : Δ → Δ × Δ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.5.1.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §3.1;
§3.3 for d(K□L) = K×L.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.1.15.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.1.8; Weibel, The
K-book, Chapter IV.
Catalogue: ht-def-diagonal-of-a-bisimplicial-set. -/
def diagonal : BisSet.{u} ⥤ SSet.{u} := (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

variable (A B : SSet.{u})

end BisSet
