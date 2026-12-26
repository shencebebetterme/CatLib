/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Central algebras: tensor categories with a central structure over a pair of braided tensor
categories, the 1-morphisms of the Morita theory of braided tensor categories.
-/
public import Canon.TensorCat.DeligneTensor
public import Canon.TensorCat.ProdBraided
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

@[expose] public section
/-! # Central algebras -/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section UnitSection

variable (C : Type*) [Category C] [MonoidalCategory C] (D : Type*) [Category D]
  [MonoidalCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- The functor `c ↦ (c, 𝟙)` into a product of monoidal categories is monoidal. -/
@[instance_reducible]
def sectLMonoidal : (Prod.sectL C (𝟙_ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.prod (Iso.refl (X ⊗ Y)) (λ_ (𝟙_ D))
      μIso_hom_natural_left := by
        intro X Y f Z
        ext <;> simp [Prod.sectL]
      μIso_hom_natural_right := by
        intro X Y Z f
        ext <;> simp [Prod.sectL]
      associativity := by
        intro X Y Z
        ext
        · simp [Prod.sectL]
        · simp [Prod.sectL]
          monoidal_coherence
      left_unitality := by
        intro X
        ext <;> simp [Prod.sectL]
      right_unitality := by
        intro X
        ext
        · simp [Prod.sectL]
        · simp [Prod.sectL]
          monoidal_coherence }

set_option backward.isDefEq.respectTransparency false in
/-- The functor `d ↦ (𝟙, d)` into a product of monoidal categories is monoidal. -/
@[instance_reducible]
def sectRMonoidal : (Prod.sectR (𝟙_ C) D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.prod (λ_ (𝟙_ C)) (Iso.refl (X ⊗ Y))
      μIso_hom_natural_left := by
        intro X Y f Z
        ext <;> simp [Prod.sectR]
      μIso_hom_natural_right := by
        intro X Y Z f
        ext <;> simp [Prod.sectR]
      associativity := by
        intro X Y Z
        ext
        · simp [Prod.sectR]
          monoidal_coherence
        · simp [Prod.sectR]
      left_unitality := by
        intro X
        ext <;> simp [Prod.sectR]
      right_unitality := by
        intro X
        ext
        · simp [Prod.sectR]
          monoidal_coherence
        · simp [Prod.sectR] }

end UnitSection

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k]

end PrTensor
