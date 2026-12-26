/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The functors that carry one involution of an identity functor to another.
-/
public import Canon.HigherFusion.FusionTwo.Classification.Superspace
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section
/-!
# Equivariant functors

## Main definitions

* `FurtherProofs.MultifusionClassification.EquivariantFunctor`: the functors that carry one
  involution of an identity functor to another.
-/

universe v v' w w'

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {Q : Type w} [Category.{v} Q] {V : Type w'} [Category.{v'} V] (τ : IdInvolution Q)
  (θ : IdInvolution V)

/-- The functors that carry one involution to another. -/
abbrev EquivariantFunctor : Type (max v v' w w') :=
  ObjectProperty.FullSubcategory
    fun F : Q ⥤ V => ∀ q : Q, F.map (τ.app q) = θ.app (F.obj q)

end FurtherProofs.MultifusionClassification
