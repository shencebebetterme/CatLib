/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Grothendieck ring of a semisimple multitensor category is a based ring.
-/
public import CatLib.TensorCategory.Grothendieck.Fusion
public import CatLib.TensorCategory.LeftRightDual
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section
open CatLib
/-! # The Grothendieck ring of a multifusion category is a based ring -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section UnitEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Endomorphisms of the unit object of a monoidal category commute. -/
theorem unit_end_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have hf : f = (ρ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hg : g = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ g ≫ (ρ_ (𝟙_ C)).hom := by
    rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  have h1 : f ≫ g = (ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom := by
    conv_lhs => rw [hf, hg]
    simp
  have h2 : g ≫ f = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g ≫ f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
    conv_lhs => rw [hf, hg]
    simp
  rw [h1, h2, whisker_exchange]

end UnitEnd

end CatLib.TensorCategory
