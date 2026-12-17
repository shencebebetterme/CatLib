/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:52:26 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Rank

/-! # Algebra objects in 2Vect on pure tensors

A multiplication is a 1-cell from the Deligne square. A unit is a
1-cell from finite-dimensional vector spaces. Their coherence is written
on pure tensors, with the associator and both unitors natural in all
variables. This presentation uses the Deligne universal property and
does not require a choice of strictification of the Deligne product.

See Douglas and Reutter, *Fusion 2-categories and a state-sum invariant
for 4-manifolds*, and Décoppet, *The Morita Theory of Fusion 2-Categories*.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod

section Coherence
variable {C : Type*} [Category* C]

/-- The pure tensor constraints for a multiplication bifunctor `m`
and an object `u`. The axioms are the naturality squares, pentagon
on quadruples and triangle on pairs. -/
structure Coherence (m : C × C ⥤ C) (u : C) where
  associator (x y z : C) : m.obj (m.obj (x,y),z) ≅ m.obj (x,m.obj (y,z))
  leftUnitor (x : C) : m.obj (u,x) ≅ x
  rightUnitor (x : C) : m.obj (x,u) ≅ x
  assoc_naturality {x y z x' y' z' : C} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    m.map (m.map (f ×ₘ g) ×ₘ h) ≫ (associator x' y' z').hom =
      (associator x y z).hom ≫ m.map (f ×ₘ m.map (g ×ₘ h))
  left_naturality {x y : C} (f : x ⟶ y) :
    m.map (𝟙 u ×ₘ f) ≫ (leftUnitor y).hom = (leftUnitor x).hom ≫ f
  right_naturality {x y : C} (f : x ⟶ y) :
    m.map (f ×ₘ 𝟙 u) ≫ (rightUnitor y).hom = (rightUnitor x).hom ≫ f
  pentagon (w x y z : C) :
    m.map ((associator w x y).hom ×ₘ 𝟙 z) ≫
      (associator w (m.obj (x,y)) z).hom ≫ m.map (𝟙 w ×ₘ (associator x y z).hom) =
        (associator (m.obj (w,x)) y z).hom ≫ (associator w x (m.obj (y,z))).hom
  triangle (x y : C) :
    (associator x u y).hom ≫ m.map (𝟙 x ×ₘ (leftUnitor y).hom) =
      m.map ((rightUnitor x).hom ×ₘ 𝟙 y)

namespace Coherence
variable {m : C × C ⥤ C} {u : C} (a : Coherence m u)

/-- The tensor on both objects and morphisms is that of `m`. -/
@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct C where
  tensorObj x y := m.obj (x,y)
  tensorHom f g := m.map (f ×ₘ g)
  whiskerLeft x _ _ g := m.map (𝟙 x ×ₘ g)
  whiskerRight f y := m.map (f ×ₘ 𝟙 y)
  tensorUnit := u
  associator := a.associator
  leftUnitor := a.leftUnitor
  rightUnitor := a.rightUnitor

/-- The coherence equations on pure tensors induce the Mathlib monoidal structure. -/
@[instance_reducible] def monoidal : MonoidalCategory C := by
  letI := a.monoidalStruct
  exact MonoidalCategory.ofTensorHom
    (fun x y => m.map_id (x,y))
    (fun _ {_ _} _ => rfl)
    (fun _ _ => rfl)
    (fun f g h k => (m.map_comp (f ×ₘ g) (h ×ₘ k)).symm)
    a.assoc_naturality a.left_naturality a.right_naturality a.pentagon a.triangle

variable [Preadditive C] [∀ x : C, (Prod.sectR x C ⋙ m).Additive]
  [∀ y : C, (Prod.sectL C y ⋙ m).Additive]

/-- Additivity of the two slices is exactly additivity of whiskering. -/
theorem preadditive : letI := a.monoidal; MonoidalPreadditive C := by
  let := a.monoidal
  exact {
    whiskerLeft_zero := fun {x y z} => (Prod.sectR x C ⋙ m).map_zero y z
    zero_whiskerRight := fun {x y z} => (Prod.sectL C x ⋙ m).map_zero y z
    whiskerLeft_add := fun {x _ _} f g => (Prod.sectR x C ⋙ m).map_add (f := f) (g := g)
    add_whiskerRight := fun {x _ _} f g => (Prod.sectL C x ⋙ m).map_add (f := f) (g := g) }

end Coherence
end Coherence

universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {X Y Z : TwoVect.{u,u+1} k}

/-- Restriction of a 1-cell out of a Deligne product to exterior pairs. -/
def onPairs (F : TwoVect.tensor X Y ⟶ Z) : RightExactBilinearFunctor k X Y Z :=
  (tensorHomEquivalence X Y Z).functor.obj F

/-- Evaluation of the nullary operation at the one-dimensional vector space. -/
def onLine (F : vect k ⟶ X) : X := F.obj.obj (FGModuleCat.of k k)

/-- A 2Vect algebra has multiplication `X ⊠ X ⟶ X` and unit `Vect ⟶ X`
with coherent isomorphisms on pure tensors. No rigidity is assumed. -/
structure Algebra (X : TwoVect.{u,u+1} k) where
  mul : TwoVect.tensor X X ⟶ X
  unit : vect k ⟶ X
  coherence : Coherence (onPairs mul).obj (onLine unit)

namespace Algebra
variable (A : Algebra X)

/-- The multiplication restricted to exterior pairs is the tensor functor. -/
@[instance_reducible] def monoidal : MonoidalCategory X.carrier :=
  A.coherence.monoidal

/-- The two kinds of whiskering are additive because each slice of the
restricted multiplication is right exact. -/
theorem preadditive : letI := A.monoidal; MonoidalPreadditive X.carrier := by
  let m := onPairs A.mul
  let (x : X) : (Prod.sectR x X.carrier ⋙ m.obj).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (m.property.2 x).1
  let (y : X) : (Prod.sectL X.carrier y ⋙ m.obj).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (m.property.1 y).1
  exact A.coherence.preadditive

/-- Scalar multiplication commutes with both kinds of whiskering. -/
theorem linear :
    letI := A.monoidal
    letI := A.preadditive
    MonoidalLinear k X.carrier := by
  let := A.monoidal
  let := A.preadditive
  let m := onPairs A.mul
  let L (x : X) := Prod.sectR x X.carrier ⋙ m.obj
  let R (y : X) := Prod.sectL X.carrier y ⋙ m.obj
  let (x : X) : (L x).Linear k := (m.property.2 x).2
  let (y : X) : (R y).Linear k := (m.property.1 y).2
  exact {
    whiskerLeft_smul := fun x {_ _} r f => (L x).map_smul r f
    smul_whiskerRight := fun r {_ _} f y => (R y).map_smul r f }

theorem tensor_obj (x y : X) :
    letI := A.monoidal
    x ⊗ y = A.mul.obj.obj ((deligne X X).tensor.obj.obj (x,y)) := rfl

theorem unit_obj :
    letI := A.monoidal
    𝟙_ X.carrier = A.unit.obj.obj (FGModuleCat.of k k) := rfl

end Algebra
end CatLib.TwoCategory.TwoVect
