/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Embeddings of super vector spaces are determined by the image of the odd line.
-/
public import CatLib.FusionCategory.Pointed.Braided.SelfBraiding
public import CatLib.TensorCategory.RelativeCenter
public import CatLib.Models.GradedVec.Scalar.Pointed
public import CatLib.FusionCategory.Witt.Products
public import CatLib.FusionCategory.Witt.SuperPresentation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Zorn

@[expose] public section
open CatLib
/-! # Embeddings of `sVec` are determined by the image of the odd line -/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple groupCohomology

universe v u u₁ u₂

namespace CatLib.TensorCategory

variable {k : Type v} [Field k]

namespace SuperVec

/-- A simple super vector space is the unit object or the odd line. -/
theorem iso_unit_or_fermionLine_of_simple (X : (SuperVec k).1) [Simple X] :
    Nonempty (X ≅ 𝟙_ (SuperVec k).1) ∨ Nonempty (X ≅ fermionLine k) := by
  let Y : VecG k (AbelianThreeCocycle.associator (VecG.sVecCocycle k)) := X
  have : Simple Y := ‹Simple X›
  obtain ⟨g, hg⟩ := (VecG.simpleClassEquiv k
    (AbelianThreeCocycle.associator (VecG.sVecCocycle k))).surjective (SimpleClass.of Y)
  obtain ⟨e⟩ := (SimpleClass.of_eq_iff).1 ((VecG.simpleClassEquiv_apply k _ g) ▸ hg)
  have hcases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  rcases hcases g with rfl | rfl
  · exact Or.inl ⟨e.symm⟩
  · exact Or.inr ⟨e.symm⟩

variable [IsAlgClosed k]

end SuperVec

end CatLib.TensorCategory
