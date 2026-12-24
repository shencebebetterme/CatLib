/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:13:05 +08:00
-/
module

public import CatLib.CategoryTheory.DerivedMonad
public import CatLib.TensorCategory.Equivariantization.Finiteness
public import CatLib.TensorCategory.Equivariantization.Separable

/-! # Triangles and the derived orbit monad

Chen, Lemma 4.4(3) and the unbounded version of the comparison in §4.
The target here is algebras for the derived orbit monad.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits Pretriangulated CategoricalGroupAction FunctorSeparation

universe w w'
variable (G C : Type*) [Group G] [Fintype G] [Category* C] [CategoricalGroupAction G C]

section
variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive (EquivariantObject G C)] [HasZeroObject (EquivariantObject G C)]
    [HasShift (EquivariantObject G C) ℤ]
    [∀ n : ℤ, (shiftFunctor (EquivariantObject G C) n).Additive]
    [Pretriangulated (EquivariantObject G C)]
    [(forget G C).CommShift ℤ] [(forget G C).IsTriangulated]

/-- Uniqueness in Lemma 4.4(3). For a fixed shift and comparison,
the forgetful functor determines the class of distinguished triangles. -/
theorem distinguished_iff_forget
    (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))
    (S : Triangle (EquivariantObject G C)) :
    S ∈ distTriang (EquivariantObject G C) ↔ (forget G C).mapTriangle.obj S ∈ distTriang C := by
  let (g : G) : (act C g).Additive := (act C g).additive_of_preserves_binary_products
  exact ((forgetSeparation G C div).map_distinguished_iff S).symm

end

variable [Abelian C] [HasDerivedCategory.{w} C]
  [HasDerivedCategory.{w'} (EquivariantObject G C)]

local instance : (induction G C).IsLeftAdjoint := (inductionAdjunction G C).isLeftAdjoint
local instance : (induction G C).IsRightAdjoint := (coinductionAdjunction G C).isRightAdjoint

/-- The monad on `D(C)` of the derived orbit-sum adjunction. -/
def derivedOrbitMonad : Monad (DerivedCategory C) :=
  (derivedAdjunction (inductionAdjunction G C)).toMonad

instance : (derivedOrbitMonad G C : DerivedCategory C ⥤ DerivedCategory C).Additive :=
  inferInstanceAs ((induction G C).mapDerivedCategory ⋙ (forget G C).mapDerivedCategory).Additive

/-- The comparison from complexes of equivariant objects to algebras
for the derived orbit monad. -/
def derivedOrbitComparison :
    DerivedCategory (EquivariantObject G C) ⥤ (derivedOrbitMonad G C).Algebra :=
  Monad.comparison (derivedAdjunction (inductionAdjunction G C))

variable (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))
include div

/-- The derived orbit monad is separable. The comparison is an equivalence
up to retracts without assuming idempotent completeness. -/
theorem derived_orbit_comparison :
    Nonempty (MonadSeparation (derivedOrbitMonad G C)) ∧
      (karoubiMap (derivedOrbitComparison G C)).IsEquivalence :=
  derived_comparison (inductionAdjunction G C) (forgetSeparation G C div)

/-- The unbounded comparison with orbit monad algebras is a triangle
equivalence when the derived category of equivariant objects splits
idempotents. This works for coherent actions. -/
def derivedOrbitTriangleComparison
    [IsIdempotentComplete (DerivedCategory (EquivariantObject G C))] :
    TriangleComparison (derivedOrbitComparison G C) (derivedOrbitMonad G C).forget :=
  triangleComparison (derivedAdjunction (inductionAdjunction G C))
    ((forgetSeparation G C div).derived (inductionAdjunction G C))

end CatLib.EquivariantObject
