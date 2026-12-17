/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:37:48 +08:00
-/
module

public import CatLib.HopfAlgebra.CoradicalRadical
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# The vector-space functor of finite right comodules

The rational-module presentation of a comodule uses the action of the
convolution dual. Restriction of scalars recovers the given vector space,
and the module morphisms are exactly the maps intertwining the coactions.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits finiteRational
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "D" => WithConv (H →ₗ[k] k)
local notation "E" => WithConv.linearEquiv k (H →ₗ[k] k)

namespace FiniteRightComodule

/-- Forget the action of the convolution dual and retain the underlying vector space. -/
def forget (k H : Type u) [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H] :
    FiniteRightComodule k H ⥤ ModuleCat.{u} k :=
  (finiteRational (WithConv.linearEquiv k (H →ₗ[k] k))).ι ⋙
    ModuleCat.restrictScalars (algebraMap k (WithConv (H →ₗ[k] k)))

instance forget_faithful : (forget k H).Faithful := by unfold forget; infer_instance
instance forget_reflectsIsomorphisms : (forget k H).ReflectsIsomorphisms := by
  unfold forget
  infer_instance
instance forget_additive : (forget k H).Additive where map_add := rfl
instance forget_linear : (forget k H).Linear k where map_smul _ _ := rfl
instance forget_preservesFiniteLimits : PreservesFiniteLimits (forget k H) := by
  unfold forget
  infer_instance
instance forget_preservesFiniteColimits : PreservesFiniteColimits (forget k H) := by
  unfold forget
  infer_instance

variable {X Y Z : FiniteRightComodule k H}

instance forget_obj_finite (X : FiniteRightComodule k H) :
    FiniteDimensional k ((forget k H).obj X) := X.property.1

/-- The underlying linear map of a morphism of comodules. -/
abbrev linear (f : X ⟶ Y) : X.obj →ₗ[k] Y.obj := f.hom.hom.restrictScalars k

theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, linear f x = linear g x) : f = g :=
  (forget k H).map_injective (ModuleCat.hom_ext (LinearMap.ext h))

/-- Every morphism of rational modules is colinear. -/
theorem map_coact (f : X ⟶ Y) (x : X.obj) :
    (linear f).rTensor H (X.coaction.coact x) = Y.coaction.coact (linear f x) :=
  (intertwiner_iff E X Y (linear f)).mp (fun a y => map_smul f.hom.hom a y) x

/-- A colinear map determines a morphism of rational modules. -/
def homMk (f : X.obj →ₗ[k] Y.obj)
    (h : ∀ x, f.rTensor H (X.coaction.coact x) = Y.coaction.coact (f x)) : X ⟶ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom (R := D) (X := X.obj) (Y := Y.obj)
    { toFun := f
      map_add' := map_add f
      map_smul' := (intertwiner_iff E X Y f).mpr h })

@[simp] theorem linear_homMk (f : X.obj →ₗ[k] Y.obj) (h) :
    linear (homMk (X := X) (Y := Y) f h) = f := rfl

/-- An invertible colinear linear map is an isomorphism of comodules. -/
def isoMk (e : X.obj ≃ₗ[k] Y.obj)
    (h : ∀ x, e.toLinearMap.rTensor H (X.coaction.coact x) = Y.coaction.coact (e x)) :
    X ≅ Y := by
  let f := homMk (X := X) (Y := Y) e.toLinearMap h
  have : IsIso ((forget k H).map f) :=
    inferInstanceAs (IsIso e.toModuleIso.hom)
  have := isIso_of_reflects_iso f (forget k H)
  exact asIso f

end FiniteRightComodule

namespace RightCoaction

variable {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : RightCoaction k H V) (σ : RightCoaction k H W)

/-- Bundling a coaction preserves the vector space, including its scalar action. -/
def underlyingEquiv : ρ.toFiniteRightComodule.obj ≃ₗ[k] V := by
  let := ρ.dualModule
  have := ρ.dualModule_tower
  let e : ρ.toFiniteRightComodule.obj ≃ₗ[D] V := LinearEquiv.refl _ _
  exact e.restrictScalars k

/-- On a bundled coaction, reconstruction of the tensor from its contractions
recovers the original coaction. -/
theorem underlyingEquiv_coact (x : ρ.toFiniteRightComodule.obj) :
    ρ.underlyingEquiv.toLinearMap.rTensor H (ρ.toFiniteRightComodule.coaction.coact x) =
      ρ.coact (ρ.underlyingEquiv x) := by
  apply contract_ext
  intro f
  rw [contract_rTensor]
  exact congrArg ρ.underlyingEquiv (contract_coact E ρ.toFiniteRightComodule (WithConv.toConv f) x)

/-- A colinear map between unbundled coactions lifts to a comodule morphism. -/
def homMk (f : V →ₗ[k] W) (h : ∀ x, f.rTensor H (ρ.coact x) = σ.coact (f x)) :
    ρ.toFiniteRightComodule ⟶ σ.toFiniteRightComodule :=
  ObjectProperty.homMk (ModuleCat.ofHom (R := D)
    (X := ρ.toFiniteRightComodule.obj) (Y := σ.toFiniteRightComodule.obj)
    { toFun := fun x => f x
      map_add' := fun x y => map_add f x y
      map_smul' := fun a x => by
        change f (contract V a.ofConv (ρ.coact x)) = contract W a.ofConv (σ.coact (f x))
        rw [← contract_rTensor, h] })

end RightCoaction
end CatLib
