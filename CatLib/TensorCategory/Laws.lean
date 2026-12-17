/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:22:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import CatLib.TensorCategory.Prerequisites
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Skeletal

/-!
# Tensor and fusion axioms on a fixed category

These predicates concern specified abelian, linear and rigid monoidal structures.
Use them when comparing different choices of structure or scalar field. The
unit-endomorphism equivalence and exactness of tensoring use the same structures.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib

universe u v w

section Monoidal

variable {C : Type u} [Category.{v} C]

variable (k : Type w) [Field k] (C) [Abelian C] [Linear k C]
variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]

/-- A multitensor category over `k` (§4.1.1) is locally finite, abelian and rigid,
with tensor product linear on morphisms in each argument. -/
class IsMultitensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] : Prop
    extends LocallyFinite k C, MonoidalLinear k C

/-- A tensor category over `k` (§4.1.1) has scalar endomorphisms of its unit,
via the canonical algebra map `k → End (𝟙_ C)`. -/
class IsTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] : Prop
    extends IsMultitensorCategory k C where
  /-- The scalar action on the tensor unit identifies its endomorphism algebra with `k`. -/
  unit_scalars : Function.Bijective (algebraMap k (End (𝟙_ C)))

/-- A multifusion category over `k` is a finite, semisimple multitensor category
(§4.1.1). The unit can be a sum of several simple objects. -/
class IsMultifusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] : Prop
    extends IsMultitensorCategory k C, FiniteAbelianCategory k C where
  /-- Every object `X` is isomorphic to a finite biproduct of simple objects. -/
  semisimple (X : C) : IsFiniteSemisimple X

/-- A fusion category (§4.1.1) is simultaneously multifusion and tensor over the
same `k`, with the same underlying monoidal and linear structures. -/
class IsFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] : Prop
    extends IsMultifusionCategory k C, IsTensorCategory k C

/-- In a tensor category over `k`, this is the canonical algebra equivalence from
`k` to the endomorphisms of the tensor unit. Its inverse extracts a scalar. -/
def TensorCategory.unitEndEquiv [IsTensorCategory k C] : k ≃ₐ[k] End (𝟙_ C) :=
  AlgEquiv.ofBijective (Algebra.ofId k _) (IsTensorCategory.unit_scalars (k := k) (C := C))

end Monoidal

section Exactness

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]

/-- Proposition 4.2.1. Tensoring a short exact sequence `S` on the left by `X`
preserves its exactness because `X ⊗ -` has both a left and a right adjoint. -/
theorem tensorLeft_shortExact (X : C) {S : ShortComplex C} (hS : S.ShortExact) :
    (S.map (tensorLeft X)).ShortExact := by
  let := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  let := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint
  exact hS.map_of_exact _

/-- Proposition 4.2.1. The two adjunctions for `- ⊗ X` also preserve a short
exact sequence `S` when one tensors on the right by `X`. -/
theorem tensorRight_shortExact (X : C) {S : ShortComplex C} (hS : S.ShortExact) :
    (S.map (tensorRight X)).ShortExact := by
  let := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  let := (tensorRightAdjunction X Xᘁ).isLeftAdjoint
  exact hS.map_of_exact _

end Exactness

end CatLib
