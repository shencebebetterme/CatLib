/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Pointed.Braided.SelfBraiding
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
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
/-! # The Müger centre of a pointed braided fusion category -/

universe t t' w v u

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- In a semisimple locally finite braided monoidal linear category an object that centralizes
every simple object is transparent. -/
theorem mugerCenter_of_forall_simple (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
    [AdmitsLocallyFinite k C] [HasSimpleBiproducts C] {X : C}
    (h : ∀ S : C, Simple S → Centralizes X S) : mugerCenter C X := by
  rw [mugerCenter_iff]
  intro Y
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose Y
  exact ((Centralizes.of_isBilimit hb fun j => (h (S j) (hS j)).symm).of_iso_left e.symm).symm

end CatLib.TensorCategory
