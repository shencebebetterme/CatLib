/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Linear.KLinear
public import CatLib.TwoCategory.Linear
public import CatLib.CategoryTheory.Bicategory.Basic
public import CatLib.CategoryTheory.Linear.FiniteSemisimple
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

/-- Bilinear horizontal composition with finite-dimensional spaces of 2-cells,
as in Douglas–Reutter, §1.1. -/
class LocallyFiniteLinear
    [∀ x y : B, Preadditive (x ⟶ y)] [∀ x y : B, Linear k (x ⟶ y)] : Prop
    extends CatLib.TwoCategory.LocallyLinear k B where
  homFinite (x y : B) : Linear.HomFinite k (x ⟶ y)

class LocallyPointed : Prop where
  hasZeroObject (x y : B) : HasZeroObject (x ⟶ y)

def IsZeroObject {E : Type u} [Bicategory.{w', v} E] (o : E) : Prop :=
  Nonempty ((o ⟶ o) ≌ Discrete PUnit.{1})

class HasZeroObject : Prop
    extends LocallyPointed B where
  exists_isZeroObject : ∃ z : B, IsZeroObject z

end Bicategory

variable (A : Type u) [Category.{v} A] [Preadditive A]

abbrev SkeletalSplitGrothendieckGroup [HasBinaryBiproducts A] : Type u :=
  FreeAbelianGroup (Skeleton A) ⧸
    AddSubgroup.closure (Set.range fun p : A × A =>
      FreeAbelianGroup.of (toSkeleton (p.1 ⊞ p.2)) -
        FreeAbelianGroup.of (toSkeleton p.1) -
        FreeAbelianGroup.of (toSkeleton p.2))

variable [HasBinaryBiproducts A]

variable {A} in
def SkeletalSplitGrothendieckGroup.mk (M : A) : SkeletalSplitGrothendieckGroup A :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (toSkeleton M))

variable [MonoidalCategory A]

def splitGrothendieckRel [MonoidalPreadditive A]
    (s t : MonoidAlgebra ℤ (Skeleton A)) : Prop :=
  ∃ M N : A,
    s = MonoidAlgebra.of ℤ _ (toSkeleton (M ⊞ N)) ∧
      t = MonoidAlgebra.of ℤ _ (toSkeleton M) + MonoidAlgebra.of ℤ _ (toSkeleton N)

abbrev SplitGrothendieckRing [MonoidalPreadditive A] : Type u :=
  RingQuot (splitGrothendieckRel A)

variable {A} in
noncomputable def SplitGrothendieckRing.mk [MonoidalPreadditive A]
    (M : A) : SplitGrothendieckRing A :=
  RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ (toSkeleton M))

end CategoryTheory
