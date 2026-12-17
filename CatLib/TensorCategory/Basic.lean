/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws

/-!
# Finite abelian, tensor, and fusion categories

A single `[FusionCategory k C]` supplies the abelian, linear, and rigid monoidal
structures on an existing category. The tensor and multitensor assumptions have
the same interface. If the ambient structures are already specified, use the
corresponding `Is...` predicates. This also permits two scalar fields to share
one tensor product. The base field is arbitrary as in EGNO §4.16.

The subclasses use `@[class] structure` to supply their own inheritance instances.
The field is recovered from the package when a caller asks for `Abelian C`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib

universe u v w

section Structures

/-- A multitensor category over `k` carries the abelian, linear and rigid monoidal structures
on `C` for which the local finiteness and bilinearity axioms hold (EGNO §4.1.1). -/
class MultitensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] where
  /-- The additive and abelian structure on the given category. -/
  [abelian : Abelian C]
  /-- Scalar multiplication on its morphisms. -/
  [linear : Linear k C]
  /-- Tensor product, unit and coherence isomorphisms. -/
  [monoidal : MonoidalCategory C]
  /-- Chosen left and right duals for this tensor product. -/
  [rigid : RigidCategory C]
  /-- Whiskering preserves addition of morphisms. -/
  [monoidalPreadditive : MonoidalPreadditive C]
  /-- Local finiteness and linearity of tensoring over `k`. -/
  [toIsMultitensorCategory : IsMultitensorCategory k C]

attribute [instance_reducible] MultitensorCategory.abelian MultitensorCategory.linear
  MultitensorCategory.monoidal MultitensorCategory.rigid

attribute [instance 100] MultitensorCategory.abelian MultitensorCategory.linear
  MultitensorCategory.monoidal MultitensorCategory.rigid MultitensorCategory.monoidalPreadditive
  MultitensorCategory.toIsMultitensorCategory

/-- A tensor category has scalar endomorphisms of its unit. The map `k → End_C(𝟙_C)`
sending `r ↦ r • id` is an algebra isomorphism (EGNO §4.1.1). -/
@[class] structure TensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    extends MultitensorCategory k C where
  /-- The canonical action on the tensor unit identifies its endomorphism algebra with `k`. -/
  [toIsTensorCategory : IsTensorCategory k C]


/-- A finite multitensor category is a multitensor category whose underlying abelian
category has finitely many simple classes and projective covers of the simples. -/
@[class] structure FiniteMultitensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    extends MultitensorCategory k C where
  /-- Finiteness is taken with respect to the same abelian and linear structures. -/
  [toFiniteAbelianCategory : FiniteAbelianCategory k C]


/-- A finite tensor category is a finite multitensor category with scalar unit
endomorphisms. Semisimplicity is an additional condition. -/
@[class] structure FiniteTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    extends FiniteMultitensorCategory k C, TensorCategory k C

/-- A multifusion category is a finite multitensor category in which every object
admits a decomposition `X ≅ ⨁ i : Fin n, S i` with each `S i` simple (EGNO §4.1.1). -/
@[class] structure MultifusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    extends FiniteMultitensorCategory k C where
  /-- Every object is a finite direct sum of simples for this abelian structure. -/
  [toIsMultifusionCategory : IsMultifusionCategory k C]


/-- A fusion category is a multifusion category with `k ≅ End_C(𝟙_C)` via the scalar
action (EGNO §4.1.1). Both parents use the same tensor product and chosen duals. -/
@[class] structure FusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    extends MultifusionCategory k C, FiniteTensorCategory k C

end Structures

section Parents

/- The field and category are determined by unification with each parent package.
When the original goal is `Abelian C` or `MonoidalCategory C`, the scalar field
may still be unknown. Search for the child package first, so solving for its
parent never starts a separate instance search for a field on an unknown type. -/

variable {k : Type w} {field : Field k} {C : Type u} {cat : Category.{v} C}

instance TensorCategory.instMultitensorCategory [s : @TensorCategory k field C cat] :
    @MultitensorCategory k field C cat := s.toMultitensorCategory

instance FiniteMultitensorCategory.instMultitensorCategory [s : @FiniteMultitensorCategory k field C cat] :
    @MultitensorCategory k field C cat := s.toMultitensorCategory

instance FiniteTensorCategory.instFiniteMultitensorCategory [s : @FiniteTensorCategory k field C cat] :
    @FiniteMultitensorCategory k field C cat := s.toFiniteMultitensorCategory

instance FiniteTensorCategory.instTensorCategory [s : @FiniteTensorCategory k field C cat] :
    @TensorCategory k field C cat := s.toTensorCategory

instance MultifusionCategory.instFiniteMultitensorCategory [s : @MultifusionCategory k field C cat] :
    @FiniteMultitensorCategory k field C cat := s.toFiniteMultitensorCategory

instance FusionCategory.instMultifusionCategory [s : @FusionCategory k field C cat] :
    @MultifusionCategory k field C cat := s.toMultifusionCategory

instance FusionCategory.instFiniteTensorCategory [s : @FusionCategory k field C cat] :
    @FiniteTensorCategory k field C cat := s.toFiniteTensorCategory

instance TensorCategory.instIsTensorCategory [s : @TensorCategory k field C cat] :
    @IsTensorCategory k field C cat s.abelian s.linear s.monoidal s.rigid s.monoidalPreadditive :=
  s.toIsTensorCategory

instance FiniteMultitensorCategory.instFiniteAbelianCategory
    [s : @FiniteMultitensorCategory k field C cat] :
    @FiniteAbelianCategory k field C cat s.abelian s.linear :=
  s.toFiniteAbelianCategory

instance MultifusionCategory.instIsMultifusionCategory [s : @MultifusionCategory k field C cat] :
    @IsMultifusionCategory k field C cat s.abelian s.linear s.monoidal s.rigid s.monoidalPreadditive :=
  s.toIsMultifusionCategory

/-- The tensor and multifusion axioms hold for the structures carried by a fusion category. -/
instance FusionCategory.toIsFusionCategory [s : @FusionCategory k field C cat] :
    @IsFusionCategory k field C cat s.abelian s.linear s.monoidal s.rigid s.monoidalPreadditive where
  toIsMultifusionCategory := s.toIsMultifusionCategory
  unit_scalars := s.toIsTensorCategory.unit_scalars

end Parents

section OfExisting

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]

/-- Use the given Mathlib instances as the structures of a multitensor category. -/
abbrev MultitensorCategory.ofExisting [IsMultitensorCategory k C] : MultitensorCategory k C where

/-- Use the given Mathlib instances as the structures of a tensor category. -/
abbrev TensorCategory.ofExisting [IsTensorCategory k C] : TensorCategory k C where
  toMultitensorCategory := MultitensorCategory.ofExisting k C

/-- Equip a multitensor category on the specified ambient structures with abelian finiteness. -/
abbrev FiniteMultitensorCategory.ofExisting [IsMultitensorCategory k C] [FiniteAbelianCategory k C] :
    FiniteMultitensorCategory k C where
  toMultitensorCategory := MultitensorCategory.ofExisting k C

/-- Use the given tensor and finite abelian structures as a finite tensor category. -/
abbrev FiniteTensorCategory.ofExisting [IsTensorCategory k C] [FiniteAbelianCategory k C] :
    FiniteTensorCategory k C where
  toFiniteMultitensorCategory := FiniteMultitensorCategory.ofExisting k C

/-- Use the given finite semisimple structures as a multifusion category. -/
abbrev MultifusionCategory.ofExisting [IsMultifusionCategory k C] : MultifusionCategory k C where
  toFiniteMultitensorCategory := FiniteMultitensorCategory.ofExisting k C

/-- Use the given Mathlib instances as the structures of a fusion category.
The tensor product, scalar action and chosen duals are preserved definitionally. -/
abbrev FusionCategory.ofExisting [IsFusionCategory k C] : FusionCategory k C where
  toMultifusionCategory := MultifusionCategory.ofExisting k C

end OfExisting

end CatLib
