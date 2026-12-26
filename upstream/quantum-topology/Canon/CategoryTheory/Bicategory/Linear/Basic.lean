/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.Basic
public import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.RingQuot
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.GroupTheory.FreeAbelianGroup

@[expose] public section
universe w w' w₂ v v₂ u u'

namespace CategoryTheory

open Limits MonoidalCategory

class Linear.HomFinite (k : Type w) [Field k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] : Prop where
  finiteDimensional_hom (M N : C) : FiniteDimensional k (M ⟶ N)

namespace Bicategory

variable (k : Type w) [Field k]
variable (B : Type u) [Bicategory.{w', v} B]

/-- A bicategory whose categories of 1-morphisms are `k`-linear is locally linear if both
compositions of its 2-morphisms are bilinear and each of its spaces of 2-morphisms has finite
dimension: it is enriched in finite-dimensional vector spaces. The general notion,
`BicategoryLinear`, does not ask for finite dimension, and this is the only difference, by
`LocallyLinear.iff_bicategoryLinear`: the delooping of finite-dimensional vector spaces is locally
linear, that of all vector spaces is not (`locallyLinear_vect`; see also
`not_locallyLinear_polynomial`). The semisimple and fusion 2-categories that rest on this class have
finite-dimensional spaces of 2-morphisms by their own definition.

See more: standard textbooks
See more: douglas-reutter-fusion-2-categories-4-manifolds p.11
Convention: each space of 2-morphisms is finite-dimensional, as the source enriches in finite-dimensional vector spaces; horizontal composition is given by the two whiskerings. -/
class LocallyLinear
    [∀ x y : B, Preadditive (x ⟶ y)] [∀ x y : B, Linear k (x ⟶ y)] : Prop where
  homFinite (x y : B) : Linear.HomFinite k (x ⟶ y)
  whiskerLeft_add {x y z : B} (p : x ⟶ y) {q r : y ⟶ z}
    (σ τ : q ⟶ r) : p ◁ (σ + τ) = p ◁ σ + p ◁ τ
  whiskerLeft_smul {x y z : B} (p : x ⟶ y) {q r : y ⟶ z}
    (t : k) (σ : q ⟶ r) : p ◁ (t • σ) = t • (p ◁ σ)
  add_whiskerRight {x y z : B} {p q : x ⟶ y}
    (σ τ : p ⟶ q) (r : y ⟶ z) : (σ + τ) ▷ r = σ ▷ r + τ ▷ r
  smul_whiskerRight {x y z : B} {p q : x ⟶ y}
    (t : k) (σ : p ⟶ q) (r : y ⟶ z) : (t • σ) ▷ r = t • (σ ▷ r)

class LocallyPointed : Prop where
  hasZeroObject (x y : B) : HasZeroObject (x ⟶ y)

def IsZeroObject {E : Type u} [Bicategory.{w', v} E] (o : E) : Prop :=
  Nonempty ((o ⟶ o) ≌ Discrete PUnit.{1})

end Bicategory

variable (A : Type u) [Category.{v} A] [Preadditive A]

variable [HasBinaryBiproducts A]

variable [MonoidalCategory A]

end CategoryTheory
