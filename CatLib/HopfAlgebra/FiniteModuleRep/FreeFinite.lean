/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:00:00 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.FreeAdjunction
public import CatLib.HopfAlgebra.FiniteModuleRep.ForgetFinite

/-! # The free representation adjunction over finite-dimensional vector spaces
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
local notation "U" => forgetFinite k H

/-- The one-dimensional left module defined by an algebra character. -/
def characterModule (ε : H →ₐ[k] k) : FiniteModuleRep k H where
  V := ModuleCat.of k k
  ρ := (Algebra.ofId k (Module.End k k)).comp ε

/-- Regard a vector space as a representation of the scalar algebra. -/
def scalarModule (V : FGModuleCat.{u} k) : FiniteModuleRep k k where
  «V» := V.obj
  ρ := Algebra.ofId k (Module.End k V)

/-- Free module on a finite-dimensional vector space. -/
def freeFinite : FGModuleCat.{u} k ⥤ FiniteModuleRep k H where
  obj V := FreeAdjunction.free k H (scalarModule k V)
  map {V W} f := {
    hom := ModuleCat.ofHom (f.hom.hom.lTensor H)
    comm a z := by
      change H ⊗[k] V at z
      induction z with
      | tmul b x =>
        change (f.hom.hom.lTensor H) ((a*b) ⊗ₜ[k] x) =
          (FreeAdjunction.free k H (scalarModule k W)).ρ a
            ((f.hom.hom.lTensor H) (b ⊗ₜ[k] x))
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
        rfl
      | add t s ht hs => rw [map_add, map_add, map_add, map_add, ht, hs] }
  map_id V := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a x
    rfl
  map_comp f g := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a x
    rfl

/-- The unit adjoins the algebra unit and the counit evaluates the action. -/
def freeFiniteAdjunction : freeFinite k H ⊣ U where
  unit := {
    app V := FGModuleCat.ofHom (TensorProduct.mk k H V 1)
    naturality := by intros; rfl }
  counit := {
    app X := FreeAdjunction.send k H _ X LinearMap.id
    naturality {X Y} f := by
      apply hom_ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a x
      exact (f.comm a x).symm }
  left_triangle_components V := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a x
    change (a*1) ⊗ₜ[k] x = a ⊗ₜ[k] x
    rw [mul_one]
  right_triangle_components X := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change X.ρ 1 x = x
    rw [map_one, Module.End.one_apply]

end CatLib.FiniteModuleRep
