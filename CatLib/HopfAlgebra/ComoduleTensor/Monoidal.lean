/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:42:02 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Colinear
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The monoidal category of finite-dimensional right comodules

The coaction on a tensor product is defined by multiplication in the bialgebra.
The comparison with ordinary tensor products is the identity on vectors,
but identifies the scalar structure restricted from the convolution dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory MonoidalCategory RightCoaction
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (X Y Z : FiniteRightComodule k H)

/-- The tensor product defined by the diagonal coaction. -/
def tensor : FiniteRightComodule k H :=
  (X.coaction.tensor Y.coaction).toFiniteRightComodule

/-- The comodule on the ground field with coefficient one. -/
def unit (k H : Type u) [Field k] [Ring H] [Bialgebra k H] : FiniteRightComodule k H :=
  (RightCoaction.unit k H).toFiniteRightComodule

/-- Identification with the vector-space tensor product. -/
def tensorEquiv : (tensor X Y).obj ≃ₗ[k] X.obj ⊗[k] Y.obj :=
  (X.coaction.tensor Y.coaction).underlyingEquiv

/-- Identification of the underlying space of the unit with the field. -/
def unitEquiv (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    (unit k H).obj ≃ₗ[k] k := (RightCoaction.unit k H).underlyingEquiv

theorem tensorEquiv_colinear : IsColinear (tensor X Y).coaction
    (X.coaction.tensor Y.coaction) (tensorEquiv X Y).toLinearMap :=
  underlying_colinear _

theorem unitEquiv_colinear : IsColinear (unit k H).coaction
    (RightCoaction.unit k H) (unitEquiv k H).toLinearMap :=
  underlying_colinear _

/-- EGNO p. 93, now on the bundled tensor product. -/
theorem tensor_coact (x : X.obj) (y : Y.obj) :
    (tensor X Y).coaction.coact ((tensorEquiv X Y).symm (x ⊗ₜ[k] y)) =
      (tensorEquiv X Y).symm.toLinearMap.rTensor H
        (combine (X.coaction.coact x) (Y.coaction.coact y)) :=
  ((tensorEquiv_colinear X Y).symm (x ⊗ₜ[k] y)).symm

theorem unit_coact (r : k) :
    (unit k H).coaction.coact ((unitEquiv k H).symm r) =
      (unitEquiv k H).symm r ⊗ₜ[k] (1 : H) :=
  ((unitEquiv_colinear (k := k) (H := H)).symm r).symm

/-- Tensoring morphisms is the tensor product of their underlying maps. -/
def tensorMap {X X' Y Y' : FiniteRightComodule k H} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor X Y ⟶ tensor X' Y' :=
  homMk ((tensorEquiv X' Y').symm.toLinearMap ∘ₗ
    TensorProduct.map (linear f) (linear g) ∘ₗ (tensorEquiv X Y).toLinearMap)
    ((tensorEquiv_colinear X' Y').symm.comp
      ((IsColinear.tensor (show IsColinear X.coaction X'.coaction (linear f) from map_coact f)
        (show IsColinear Y.coaction Y'.coaction (linear g) from map_coact g)).comp
        (tensorEquiv_colinear X Y)))

/-- Lift a colinear linear equivalence, retaining the specified underlying map. -/
def isoOfColinear {X Y : FiniteRightComodule k H} {e : X.obj ≃ₗ[k] Y.obj}
    (h : IsColinear X.coaction Y.coaction e.toLinearMap) : X ≅ Y :=
  isoMk e h

/-- Reassociation is the ordinary associator between the underlying vector spaces. -/
def associatorIso : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  isoOfColinear <| (tensorEquiv_colinear (tensor X Y) Z).trans <|
    ((tensorEquiv_colinear X Y).congr (IsColinear.refl Z.coaction)).trans <|
    (isColinear_assoc X.coaction Y.coaction Z.coaction).trans <|
    ((IsColinear.refl X.coaction).congr (tensorEquiv_colinear Y Z).symm).trans <|
    (tensorEquiv_colinear X (tensor Y Z)).symm

/-- The usual left unit constraint is colinear. -/
def leftUnitorIso : tensor (unit k H) X ≅ X :=
  isoOfColinear <| (tensorEquiv_colinear (unit k H) X).trans <|
    (unitEquiv_colinear.congr (IsColinear.refl X.coaction)).trans (isColinear_lid X.coaction)

/-- The usual right unit constraint is colinear. -/
def rightUnitorIso : tensor X (unit k H) ≅ X :=
  isoOfColinear <| (tensorEquiv_colinear X (unit k H)).trans <|
    ((IsColinear.refl X.coaction).congr unitEquiv_colinear).trans (isColinear_rid X.coaction)

@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (FiniteRightComodule k H) where
  tensorObj := tensor
  tensorUnit := unit k H
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

attribute [local instance] monoidalStruct

/-- The underlying vector-space functor detects all the coherence equations. -/
def inducingData : Monoidal.InducingFunctorData (forget k H) where
  μIso X Y := (tensorEquiv X Y).symm.toModuleIso
  εIso := (unitEquiv k H).symm.toModuleIso
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

/-- EGNO §5.4. The category of finite-dimensional right comodules is monoidal. -/
instance monoidalCategory : MonoidalCategory (FiniteRightComodule k H) :=
  Monoidal.induced _ inducingData

instance forget_monoidal : (forget k H).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal _ inducingData).toMonoidal

instance monoidalPreadditive : MonoidalPreadditive (FiniteRightComodule k H) :=
  monoidalPreadditive_of_faithful (forget k H)

instance monoidalLinear : MonoidalLinear k (FiniteRightComodule k H) :=
  MonoidalLinear.ofFaithful k (forget k H)

theorem forget_μ (X Y : FiniteRightComodule k H) :
    (Functor.LaxMonoidal.μ (forget k H) X Y).hom = (tensorEquiv X Y).symm.toLinearMap := rfl

theorem forget_δ (X Y : FiniteRightComodule k H) :
    (Functor.OplaxMonoidal.δ (forget k H) X Y).hom = (tensorEquiv X Y).toLinearMap := rfl

theorem forget_ε :
    (Functor.LaxMonoidal.ε (forget k H)).hom = (unitEquiv k H).symm.toLinearMap := rfl

theorem forget_η :
    (Functor.OplaxMonoidal.η (forget k H)).hom = (unitEquiv k H).toLinearMap := rfl

end CatLib.FiniteRightComodule
