/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:25:32 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Exact
public import Mathlib.RingTheory.Bialgebra.Equiv

/-! # Restriction of diagonal tensor products along a bialgebra map -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type u) [Field k] {A : Type v} {H : Type w}
    [Ring A] [Ring H] [Bialgebra k A] [Bialgebra k H] (π : H →ₐc[k] A)

/-- Retain the vector space and precompose the action. -/
def pullback (X : ModuleRep k A) : ModuleRep k H where
  V := X.V
  ρ := X.ρ.comp π.toAlgHom

theorem pullback_tensor_ρ (X Y : ModuleRep k A) (a : H) :
    (tensor (pullback k π X) (pullback k π Y)).ρ a = (tensor X Y).ρ (π a) := by
  refine TensorProduct.ext' fun x y => ?_
  have ht := tensor_ρ_apply_tmul X Y (π a) x y
  rw [← CoalgHomClass.map_comp_comul_apply π a, TensorProduct.map_map] at ht
  exact (tensor_ρ_apply_tmul (pullback k π X) (pullback k π Y) a x y).trans ht.symm

namespace Diagonal

/-- Restriction of scalars on the underlying modules. -/
abbrev restrict : Diagonal k A ⥤ Diagonal k H :=
  ModuleCat.restrictScalars π.toAlgHom.toRingHom

instance : (restrict k π).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u} π.toAlgHom.toRingHom).Additive

instance : Limits.PreservesFiniteLimits (restrict k π) :=
  inferInstanceAs (Limits.PreservesFiniteLimits (ModuleCat.restrictScalars.{u} π.toAlgHom.toRingHom))

instance : Limits.PreservesFiniteColimits (restrict k π) :=
  inferInstanceAs (Limits.PreservesFiniteColimits (ModuleCat.restrictScalars.{u} π.toAlgHom.toRingHom))

def restrictUnit : (restrict k π).obj (𝟙_ (Diagonal k A)) ≅ 𝟙_ (Diagonal k H) := by
  let a := Bialgebra.counitAlgHom k A
  let b := Bialgebra.counitAlgHom k H
  have eq : b = a.comp π.toAlgHom := by
    ext x
    exact (CoalgHomClass.counit_comp_apply π x).symm
  exact (ModuleCat.restrictScalarsComp'App π.toAlgHom.toRingHom a.toRingHom b.toRingHom
    (congrArg AlgHom.toRingHom eq) (ModuleCat.of k k)).symm

/-- The two ways of restricting scalars to the base field agree. -/
def restrictRepIso (X : Diagonal k A) :
    (ofModule k H).obj ((restrict k π).obj X) ≅ pullback k π ((ofModule k A).obj X) := by
  let e : ((ofModule k H).obj ((restrict k π).obj X)).V ≃ₗ[k] ((ofModule k A).obj X).V :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change π.toAlgHom (algebraMap k H r) • (show ↥(show ModuleCat.{u} A from X) from x) = algebraMap k A r • (show ↥(show ModuleCat.{u} A from X) from x)
        rw [π.toAlgHom.commutes] }
  exact isoMk e.toModuleIso fun _ _ => rfl

def restrictTensor (X Y : Diagonal k A) :
    (restrict k π).obj (X ⊗ Y) ≅
      (restrict k π).obj X ⊗ (restrict k π).obj Y := by
  let U := (ofModule k A).obj X
  let V := (ofModule k A).obj Y
  let e : pullback k π (tensor U V) ≅ tensor (pullback k π U) (pullback k π V) :=
    isoMk (Iso.refl _) fun a t => LinearMap.congr_fun (pullback_tensor_ρ k π U V a).symm t
  exact (toModule k H).mapIso (e ≪≫ tensorIso (restrictRepIso k π X).symm
    (restrictRepIso k π Y).symm)

end Diagonal
end CatLib.ModuleRep
