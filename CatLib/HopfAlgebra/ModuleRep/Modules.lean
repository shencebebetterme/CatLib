/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:56:18 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # The equivalence with Mathlib's category of all H-modules -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory
universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H]
set_option backward.isDefEq.respectTransparency false

/-- The H-module corresponding to an algebra action. -/
def toModuleObj (X : ModuleRep k H) : ModuleCat.{u} H :=
  letI := Module.compHom X.V X.ρ.toRingHom
  ModuleCat.of H X.V

def toModule : ModuleRep k H ⥤ ModuleCat.{u} H where
  obj := toModuleObj k H
  map {X Y} f := ModuleCat.ofHom (X := toModuleObj k H X) (Y := toModuleObj k H Y)
    { toFun := fun x => (linear f).hom x
      map_add' := map_add (linear f).hom
      map_smul' := comm f }

/-- Restrict scalars along k → H and retain the H-action. -/
def ofModule : ModuleCat.{u} H ⥤ ModuleRep k H where
  obj X := { V := (ModuleCat.restrictScalars (algebraMap k H)).obj X
             ρ := RestrictScalars.lsmul k H X }
  map {X Y} f := homMk ((ModuleCat.restrictScalars (algebraMap k H)).map f)
    fun a x => f.hom.map_smul a x
  map_id _ := rfl
  map_comp _ _ := rfl

def underlyingEquiv (X : ModuleRep k H) : ((ofModule k H).obj ((toModule k H).obj X)).V ≃ₗ[k] X.V where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change X.ρ (algebraMap k H r) x = r • (show X.V from x)
    rw [X.ρ.commutes]
    rfl

/-- This presentation includes every module, including the regular H-module
when H is infinite-dimensional. -/
def moduleEquivalence : ModuleRep k H ≌ ModuleCat.{u} H where
  functor := toModule k H
  inverse := ofModule k H
  unitIso := NatIso.ofComponents
    (fun X => isoMk (underlyingEquiv k H X).symm.toModuleIso fun _ _ => rfl) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

end CatLib.ModuleRep
