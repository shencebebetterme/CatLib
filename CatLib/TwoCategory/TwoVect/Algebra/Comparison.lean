/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:55:24 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Operations
public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives

/-! # Reconstructing a 2Vect algebra from a monoidal category

The lifted multiplication need only agree with the original tensor
product up to natural isomorphism. Transport the constraints along this
isomorphism and the unit comparison, retaining the actual bifunctor
obtained from the Deligne lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace Coherence
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Full] [F.Faithful] (m : C × C ⥤ C) (u : C)
  (μ : F.prod F ⋙ MonoidalCategory.tensor D ≅ m ⋙ F) (ε : 𝟙_ D ≅ F.obj u)

/-- Representatives for the tensor product and unit, using the specified
binary and nullary comparisons. -/
def representatives : TensorRepresentatives F where
  tensor x y := m.obj (x,y)
  unit := u
  tensorIso x y := μ.app (x,y)
  unitIso := ε

/-- Pull back the constraints, but use `m.map` itself on pairs of arrows. -/
@[instance_reducible] def comparisonStruct : MonoidalCategoryStruct C :=
  { (representatives F m u μ ε).monoidalStruct with
    tensorHom := fun f g => m.map (f ×ₘ g)
    whiskerLeft := fun x {_ _} f => m.map (𝟙 x ×ₘ f)
    whiskerRight := fun f y => m.map (f ×ₘ 𝟙 y) }

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the comparison identifies the given map on each pair
of arrows with the transported tensor of their images. -/
def inducingData :
    letI := comparisonStruct F m u μ ε
    Monoidal.InducingFunctorData F := by
  have eq {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') :
      F.map (m.map (f ×ₘ g)) =
        (μ.app (x,y)).inv ≫ (F.map f ⊗ₘ F.map g) ≫ (μ.app (x',y')).hom :=
    ((Iso.inv_comp_eq _).mpr (μ.hom.naturality (f ×ₘ g))).symm
  letI := comparisonStruct F m u μ ε
  exact {
    μIso := fun x y => μ.app (x,y)
    εIso := ε
    tensorHom_eq := eq
    whiskerLeft_eq := fun x {_ _} f => by
      rw [← MonoidalCategory.id_tensorHom, ← F.map_id]
      exact eq (𝟙 x) f
    whiskerRight_eq := fun {_ _} f y => by
      rw [← MonoidalCategory.tensorHom_id, ← F.map_id]
      exact eq f (𝟙 y)
    associator_eq := fun x y z => F.map_preimage _
    leftUnitor_eq := fun x => F.map_preimage _
    rightUnitor_eq := fun x => F.map_preimage _ }

/-- Coherence is invariant under natural isomorphisms of operations. -/
def ofComparison : Coherence m u := by
  letI := comparisonStruct F m u μ ε
  letI := Monoidal.induced F (inducingData F m u μ ε)
  exact {
    associator := fun x y z => α_ x y z
    leftUnitor := fun x => λ_ x
    rightUnitor := fun x => ρ_ x
    assoc_naturality := fun f g h => MonoidalCategory.associator_naturality f g h
    left_naturality := fun f => MonoidalCategory.leftUnitor_naturality f
    right_naturality := fun f => MonoidalCategory.rightUnitor_naturality f
    pentagon := MonoidalCategory.pentagon
    triangle := MonoidalCategory.triangle }

/-- The comparison functor becomes strong monoidal for this coherence. -/
@[instance_reducible] def comparisonMonoidal :
    letI := (ofComparison F m u μ ε).monoidal
    F.Monoidal :=
  letI := comparisonStruct F m u μ ε
  Monoidal.fromInducedMonoidal F (inducingData F m u μ ε)

end Coherence

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (X : TwoVect.{u,u+1} k)
  [MonoidalCategory X.carrier] [MonoidalPreadditive X.carrier] [MonoidalLinear k X.carrier]

/-- A finite semisimple monoidal category with bilinear tensor gives an
algebra object. The multiplication is Deligne extension of `⊗`, and the
unit is the linear functor classified by the original unit object. -/
def ofMonoidal : Algebra X where
  mul := liftedMul X
  unit := liftedUnit X
  coherence := Coherence.ofComparison (𝟭 X.carrier) _ _
    (liftedMulIso X).symm (liftedUnitIso X).symm

/-- The round trip from a monoidal category to a 2Vect algebra and
back is a strong monoidal comparison on the identity functor. The source
uses the reconstructed structure and the target the original one. -/
@[instance_reducible] def comparisonMonoidal :
    @Functor.Monoidal X.carrier _ (ofMonoidal X).monoidal X.carrier _
      (inferInstance : MonoidalCategory X.carrier) (𝟭 X.carrier) :=
  Coherence.comparisonMonoidal (𝟭 X.carrier) (onPairs (liftedMul X)).obj
    (onLine (liftedUnit X)) (liftedMulIso X).symm (liftedUnitIso X).symm

end CatLib.TwoCategory.TwoVect
