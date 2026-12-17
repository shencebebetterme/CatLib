/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:25:17 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Tensor
public import CatLib.HopfAlgebra.ModuleRep.Monoidal

/-!
# The monoidal category of finite-dimensional bialgebra representations

Coassociativity makes the usual associator of vector spaces an intertwiner.
The two counit laws do the same for the unitors. The faithful forgetful
functor then induces all coherence laws, with identity tensor comparisons.
No finite-dimensionality assumption on the bialgebra is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory MonoidalCategory Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    (X Y Z : FiniteModuleRep k A)

/-- Coassociativity identifies the two actions on a triple tensor product. -/
theorem associator_comm (a : A) (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    TensorProduct.assoc k X.V Y.V Z.V ((tensor (tensor X Y) Z).ρ a t) =
      (tensor X (tensor Y Z)).ρ a (TensorProduct.assoc k X.V Y.V Z.V t) :=
  ModuleRep.associator_comm X.asModuleRep Y.asModuleRep Z.asModuleRep a t

/-- The left counit law makes the left unitor linear over the bialgebra. -/
theorem leftUnitor_comm (a : A) (t : k ⊗[k] X.V) :
    TensorProduct.lid k X.V ((tensor (unit k A) X).ρ a t) =
      X.ρ a (TensorProduct.lid k X.V t) :=
  ModuleRep.leftUnitor_comm X.asModuleRep a t

/-- The right counit law makes the right unitor linear over the bialgebra. -/
theorem rightUnitor_comm (a : A) (t : X.V ⊗[k] k) :
    TensorProduct.rid k X.V ((tensor X (unit k A)).ρ a t) =
      X.ρ a (TensorProduct.rid k X.V t) :=
  ModuleRep.rightUnitor_comm X.asModuleRep a t

/-- The usual associator, regarded as an isomorphism of representations. -/
def associatorIso : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  isoMk (α_ X.V Y.V Z.V) (associator_comm X Y Z)

/-- The usual left unitor on a representation. -/
def leftUnitorIso : tensor (unit k A) X ≅ X :=
  isoMk (λ_ X.V) (leftUnitor_comm X)

/-- The usual right unitor on a representation. -/
def rightUnitorIso : tensor X (unit k A) ≅ X :=
  isoMk (ρ_ X.V) (rightUnitor_comm X)

/-- The tensor operations on finite-dimensional representations. -/
@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (FiniteModuleRep k A) where
  tensorObj := tensor
  tensorUnit := unit k A
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

attribute [local instance] monoidalStruct

/-- All tensor operations agree with those on the underlying vector spaces. -/
def inducingData : Monoidal.InducingFunctorData (forget k A) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X _ _ f := by
    change (𝟙 X.V ⊗ₘ f.hom) = 𝟙 _ ≫ (X.V ◁ f.hom) ≫ 𝟙 _
    simp
  whiskerRight_eq f Y := by
    change (f.hom ⊗ₘ 𝟙 Y.V) = 𝟙 _ ≫ (f.hom ▷ Y.V) ≫ 𝟙 _
    simp
  tensorHom_eq f g := by
    change (f.hom ⊗ₘ g.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    simp
  associator_eq X Y Z := by
    change (α_ X.V Y.V Z.V).hom = _
    simp
    change _ = 𝟙 _ ≫ (𝟙 (X.V ⊗ Y.V : ModuleCat k) ▷ Z.V) ≫ (α_ X.V Y.V Z.V).hom
    simp
  leftUnitor_eq X := by
    change (λ_ X.V).hom = _
    simp
    change _ = 𝟙 _ ≫ (𝟙 (𝟙_ (ModuleCat.{u} k)) ▷ X.V) ≫ (λ_ X.V).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.V).hom = _
    simp
    change _ = 𝟙 _ ≫ (X.V ◁ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫ (ρ_ X.V).hom
    simp

/-- EGNO §5.2: finite-dimensional left modules over a bialgebra form a monoidal category. -/
instance : MonoidalCategory (FiniteModuleRep k A) := Monoidal.induced _ inducingData

/-- The forgetful functor preserves the tensor product and unit with identity comparisons. -/
instance : (forget k A).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal _ inducingData).toMonoidal

instance : MonoidalPreadditive (FiniteModuleRep k A) :=
  monoidalPreadditive_of_faithful (forget k A)

instance : MonoidalLinear k (FiniteModuleRep k A) :=
  MonoidalLinear.ofFaithful k (forget k A)

end CatLib.FiniteModuleRep
