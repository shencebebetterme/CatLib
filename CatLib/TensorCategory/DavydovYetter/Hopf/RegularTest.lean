/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:42:23 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.YonedaLift
public import CatLib.HopfAlgebra.FiniteComodule
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! # Regular evaluation of a bar cochain

The identity and fiber functors and the induction presentation of the
double all lead to the same recursion. The single-variable calculation
is isolated in `RegularTest`.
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

/-- Right-associated powers, including a final coefficient. -/
def tensorPower (H : Type u) [AddCommGroup H] [Module k H] :
    ℕ → ModuleCat.{u} k → ModuleCat.{u} k
  | 0, W => W
  | n+1, W => ModuleCat.of k H ⊗ tensorPower H n W

/-- A coaction on underlying vector spaces and a right adjoint to
the monad, related by regular evaluation on one tensor factor. -/
structure RegularTest (H : Type u) [AddCommGroup H] [Module k H] [Coalgebra k H]
    {L : D ⥤ C} {U : C ⥤ D} (a : L ⊣ U) (V : D ⥤ ModuleCat.{u} k) where
  coaction (X : C) : LeftCoaction k H (V.obj (U.obj X))
  natural {X Y : C} (f : X ⟶ Y) (x : V.obj (U.obj X)) :
    (V.map (U.map f)).hom.lTensor H ((coaction X).coact x) =
      (coaction Y).coact (V.map (U.map f) x)
  ad : D → D
  split (W : D) : V.obj (ad W) ≃ₗ[k] H ⊗[k] V.obj W
  transpose (X W : D) : (U.obj (L.obj X) ⟶ W) ≃ (X ⟶ ad W)
  evaluate (X W : D) (f : U.obj (L.obj X) ⟶ W) (x : V.obj X) :
    split W (V.map (transpose X W f) x) =
      (V.map f).hom.lTensor H ((coaction (L.obj X)).coact (V.map (a.unit.app X) x))

namespace RegularTest
variable (r : RegularTest H a V)

/-- Iterate an object assignment independently of its presentation. -/
def powerObj (J : D → D) : ℕ → D → D
  | 0, W => W
  | n+1, W => J (powerObj J n W)

def powerEquiv (J : D → D) (b : ∀ W, V.obj (J W) ≃ₗ[k] H ⊗[k] V.obj W) :
    (n : ℕ) → (W : D) → V.obj (powerObj J n W) ≃ₗ[k] tensorPower H n (V.obj W)
  | 0, W => LinearEquiv.refl k (V.obj W)
  | n+1, W => (b (powerObj J n W)).trans
      (TensorProduct.congr (LinearEquiv.refl k H) (powerEquiv J b n W))

/-- The same adjoint presentation works with different free functors. -/
abbrev iterate := powerObj r.ad

abbrev coordinates := powerEquiv (V := V) r.ad r.split

/-- Untwist the last free module by adjunction, and each earlier
one by the one-variable correspondence. -/
def read : (n : ℕ) → (X Y : C) → (T (n+1) X ⟶ Y) ≃ (U.obj X ⟶ r.iterate n (U.obj Y))
  | 0, X, Y => a.homEquiv (U.obj X) Y
  | n+1, X, Y => (read n ((G).obj X) Y).trans
      (r.transpose (U.obj X) (r.iterate n (U.obj Y)))

local notation "A" => fun n X => RegularTest.iterate r n (U.obj X)
local notation "Z" => fun n W => tensorPower H n (CategoryTheory.Functor.obj V (U.obj W))
variable (n : ℕ) (X Y : C)

def realize (g : U.obj X ⟶ A n Y) : M X →ₗ[k] Z n Y :=
  (r.coordinates n (U.obj Y)).toLinearMap ∘ₗ (V.map g).hom

def value (f : T (n+1) X ⟶ Y) : M X →ₗ[k] Z n Y := r.realize n X Y (r.read n X Y f)

theorem value_zero (f : T 1 X ⟶ Y) (x : M X) :
    r.value 0 X Y f x = V.map (U.map f) (V.map (a.unit.app (U.obj X)) x) := by
  change V.map (a.homEquiv _ Y f) x = _
  rw [Adjunction.homEquiv_unit, V.map_comp]
  rfl

def universal (W : D) : V.obj W →ₗ[k] H ⊗[k] V.obj (U.obj (L.obj W)) :=
  (r.coaction (L.obj W)).coact ∘ₗ (V.map (a.unit.app W)).hom

theorem value_succ (f : T (n+2) X ⟶ Y) (x : M X) :
    r.value (n+1) X Y f x =
      (r.value n ((G).obj X) Y f).lTensor H (r.universal (U.obj X) x) := by
  let g := r.read n ((G).obj X) Y f
  change (r.coordinates n (U.obj Y)).toLinearMap.lTensor H
    (r.split (A n Y) (V.map (r.transpose (U.obj X) (A n Y) g) x)) = _
  rw [r.evaluate]
  exact (LinearMap.lTensor_comp_apply _ _ _ _).symm

end RegularTest

end CatLib.DavydovYetter.Hopf
