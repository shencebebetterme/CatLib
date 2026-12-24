/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:43:25 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularTest

/-! # Linearity of the regular evaluation equivalence
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped ModuleCat
universe u
variable {k H : Type u} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
  {C D : Type*} [Category.{u} C] [Category.{u} D]
  {L : D ⥤ C} {U : C ⥤ D} {a : L ⊣ U} {V : D ⥤ ModuleCat.{u} k}
local notation "G" => Adjunction.toComonad a
local notation "P" => CatLib.Bar.power (Comonad.toFunctor (G))
local notation "T" => CatLib.Bar.term (Comonad.toFunctor (G))
local notation "M" => fun X => CategoryTheory.Functor.obj V (U.obj X)
namespace RegularTest
variable (r : RegularTest H a V)
local notation "A" => fun n X => RegularTest.iterate r n (U.obj X)
local notation "Z" => fun n W => tensorPower H n (CategoryTheory.Functor.obj V (U.obj W))
variable (n : ℕ) (X Y : C)

variable [V.Faithful]

theorem realize_injective : Function.Injective (r.realize n X Y) := by
  intro f g h
  apply V.map_injective
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (r.coordinates n (U.obj Y)).injective (LinearMap.congr_fun h x)

theorem value_injective : Function.Injective (r.value n X Y) :=
  (r.realize_injective n X Y).comp (r.read n X Y).injective

variable [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [U.Additive] [U.Linear k] [V.Additive] [V.Linear k]

def realizeLinear : (U.obj X ⟶ A n Y) →ₗ[k] M X →ₗ[k] Z n Y where
  toFun := r.realize n X Y
  map_add' f g := by
    unfold realize
    rw [V.map_add]
    exact LinearMap.ext fun x => map_add (r.coordinates n (U.obj Y)) _ _
  map_smul' c f := by
    unfold realize
    rw [V.map_smul]
    exact LinearMap.ext fun x => map_smul (r.coordinates n (U.obj Y)) c _

def valueLinear : (T (n+1) X ⟶ Y) →ₗ[k] M X →ₗ[k] Z n Y where
  toFun := r.value n X Y
  map_add' f g := by
    induction n generalizing X with
    | zero =>
      apply LinearMap.ext
      intro x
      rw [LinearMap.add_apply, value_zero, value_zero, value_zero, U.map_add, V.map_add]
      rfl
    | succ n ih =>
      apply LinearMap.ext
      intro x
      erw [LinearMap.add_apply, value_succ, value_succ, value_succ, ih ((G).obj X) f g,
        LinearMap.lTensor_add]
      rfl
  map_smul' c f := by
    simp only [RingHom.id_apply]
    induction n generalizing X with
    | zero =>
      apply LinearMap.ext
      intro x
      rw [LinearMap.smul_apply, value_zero, value_zero, U.map_smul, V.map_smul]
      rfl
    | succ n ih =>
      apply LinearMap.ext
      intro x
      erw [LinearMap.smul_apply, value_succ, value_succ, ih ((G).obj X) f,
        LinearMap.lTensor_smul]
      rfl

def readLinear : (T (n+1) X ⟶ Y) ≃ₗ[k] (U.obj X ⟶ A n Y) where
  toEquiv := r.read n X Y
  map_add' f g := (r.realize_injective n X Y)
    (((r.valueLinear n X Y).map_add f g).trans
      ((r.realizeLinear n X Y).map_add (r.read n X Y f) (r.read n X Y g)).symm)
  map_smul' c f := (r.realize_injective n X Y)
    ((map_smul (r.valueLinear n X Y) c f).trans
      (map_smul (r.realizeLinear n X Y) c (r.read n X Y f)).symm)

end RegularTest

end CatLib.DavydovYetter.Hopf
