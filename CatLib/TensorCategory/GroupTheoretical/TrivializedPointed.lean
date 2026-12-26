/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
/-
The dual category is pointed when a subcategory of the centre containing its centralizer acts
trivially.
-/
public import CatLib.TensorCategory.Bimodule.ExactModule
public import CatLib.TensorCategory.Center.Regular
public import CatLib.TensorCategory.ActionAdjunction
public import CatLib.TensorCategory.AssociatorTwist
public import CatLib.TensorCategory.CyclicTwoRep
public import CatLib.CategoryTheory.Abelian.SeriesCriteria
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.TensorCategory.LengthFunction
public import CatLib.Models.GradedVec.Scalar.Simples
public import CatLib.CategoryTheory.Linear.Exact
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section
open CatLib
/-! # Pointedness of the dual category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open CategoryTheory.Semisimple

universe w v₁ u₁ v₂ u₂ v u

namespace CatLib.TensorCategory.GroupTheoretical

section Splitting

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [AdmitsLocallyFinite k D] [HasSimpleBiproducts D]

include k in
/-- In a semisimple category a non-zero morphism out of a simple object has a retraction. -/
theorem exists_retraction_of_ne_zero {Z U : D} [Simple Z] {g : Z ⟶ U} (hg : g ≠ 0) :
    ∃ r : U ⟶ Z, g ≫ r = 𝟙 Z := by
  have := AdmitsLocallyFinite.hasKernels k D
  obtain ⟨E⟩ := nonempty_decomposition_out k U
  have hj : ∃ j, g ≫ E.π j ≠ 0 := by
    by_contra hcon
    apply hg
    rw [← E.comp_total g]
    exact Finset.sum_eq_zero fun j _ => by
      rw [not_not.mp fun hj => hcon ⟨j, hj⟩, zero_comp]
  obtain ⟨j, hj⟩ := hj
  have := isIso_of_hom_simple hj
  exact ⟨E.π j ≫ inv (g ≫ E.π j), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

end Splitting

end CatLib.TensorCategory.GroupTheoretical
