/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:49:32 +08:00
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Algebra.Algebra.RestrictScalars

/-! # Linear representations of an algebra on arbitrary modules

An algebra homomorphism into the endomorphism algebra specifies a module.
Intertwiners and their composition come from Mathlib's representation category.
Keeping the ground-field module explicit makes tensor products over that field
available even for noncommutative H.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H]

/-- A left H-module presented by its action on a k-vector space. -/
structure ModuleRep where
  V : ModuleCat.{u} k
  ρ : H →ₐ[k] Module.End k V

namespace ModuleRep
variable {k H}

abbrev asRep (X : ModuleRep k H) : Rep k H := Rep.of X.ρ.toMonoidHom

instance : Category (ModuleRep k H) :=
  inferInstanceAs (Category (InducedCategory (Rep k H) asRep))

variable {X Y Z : ModuleRep k H}

/-- Underlying linear map of an intertwiner. -/
abbrev linear (f : X ⟶ Y) : X.V ⟶ Y.V :=
  ModuleCat.ofHom f.hom.hom.toLinearMap

theorem comm (f : X ⟶ Y) (a : H) (x : X.V) :
    (linear f).hom (X.ρ a x) = Y.ρ a ((linear f).hom x) :=
  LinearMap.congr_fun (f.hom.hom.isIntertwining' a) x

/-- Construct an H-linear map from its underlying k-linear map. -/
def homMk (g : X.V ⟶ Y.V) (h : ∀ a x, g.hom (X.ρ a x) = Y.ρ a (g.hom x)) : X ⟶ Y :=
  InducedCategory.homMk (Rep.ofHom { g.hom with isIntertwining' a := LinearMap.ext (h a) })

theorem hom_ext {f g : X ⟶ Y} (h : linear f = linear g) : f = g := by
  apply InducedCategory.Hom.ext
  exact Rep.hom_ext <| by ext x; exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x

/-- An invertible intertwiner is an isomorphism in the representation category. -/
def isoMk (i : X.V ≅ Y.V) (h : ∀ a x, i.hom.hom (X.ρ a x) = Y.ρ a (i.hom.hom x)) : X ≅ Y where
  hom := homMk i.hom h
  inv := homMk i.inv fun a y => by
    apply i.toLinearEquiv.injective
    change i.toLinearEquiv (i.toLinearEquiv.symm _) = i.hom.hom (X.ρ a _)
    rw [LinearEquiv.apply_symm_apply, h]
    exact congrArg (Y.ρ a) (i.toLinearEquiv.apply_symm_apply y).symm
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

variable (k H)

/-- Forget the action to the underlying vector space of arbitrary dimension. -/
def forget : ModuleRep k H ⥤ ModuleCat.{u} k where
  obj X := X.V
  map f := linear f

instance : (forget k H).Faithful where
  map_injective h := hom_ext h

end ModuleRep
end CatLib
