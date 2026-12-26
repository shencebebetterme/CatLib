/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Algebras of the centre transported along braided functors, and their connected summands.
-/
public import CatLib.TensorCategory.Bimodule.Ambient
public import CatLib.TensorCategory.Bimodule.Regular
public import CatLib.TensorCategory.Center.Averaging.LaxHalfBraiding
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.Component
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Retract
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section
/-! # Central algebras and their connected summands -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open Functor.OplaxMonoidal

universe w v₁ u₁ v u

namespace CatLib.TensorCategory.GroupTheoretical

open scoped Obj

section Transport

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] (G : V ⥤ C) [G.Monoidal] (A : V) [MonObj A]

/-- Monoidal functors preserve separable algebras. -/
theorem isSeparableAlgebra_obj (h : IsSeparableAlgebra A) : IsSeparableAlgebra (G.obj A) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨G.map s ≫ δ G A A, ?_, ?_, ?_⟩
  · simp [← Functor.map_comp, h1]
  · have h2' := congrArg (fun f => Functor.LaxMonoidal.μ G A A ≫ G.map f ≫ δ G A A) h2
    simp only [Functor.map_comp, Category.assoc] at h2'
    simp only [Functor.obj.μ_def, Category.assoc]
    rw [← h2', Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  · have h3' := congrArg (fun f => Functor.LaxMonoidal.μ G A A ≫ G.map f ≫ δ G A A) h3
    simp only [Functor.map_comp, Category.assoc] at h3'
    simp only [Functor.obj.μ_def, Category.assoc]
    rw [← h3', Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

variable [Preadditive V] [Preadditive C] [G.Additive]

end Transport

end CatLib.TensorCategory.GroupTheoretical
