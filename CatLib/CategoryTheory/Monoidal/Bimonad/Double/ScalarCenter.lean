/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:32:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.ScalarLaw

/-! # Computing the coend of the center over a commutative ring -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.ScalarSum
open CategoryTheory MonoidalCategory Category Limits
open Bimonad MonadAlgebras Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {C : Type*} [Category* C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {I : Type} [Finite I] {V : I → C} (s : ScalarGenerators k V) [HasFiniteBiproducts C]
open scoped Centralizer
abbrev ordinary := scalarCentralizer s (𝟭 C)
abbrev induction := (ordinary s).free
abbrev Z := (ordinary s).monad

theorem linear_map {X Y : C} (f : X ⟶ Y) : (Z s).map f = (ordinary s).map f := by
  apply Centralizer.map_unique
  intro U
  exact (ordinary s).rel.natural f U

instance additive : (Z s).toFunctor.Additive where
  map_add {X Y} f g := by
    rw [linear_map,linear_map,linear_map]
    exact (ordinary s).functor.map_add

instance linear : (Z s).toFunctor.Linear k where
  map_smul {X Y} f a := by
    rw [linear_map,linear_map]
    exact (ordinary s).functor.map_smul a f

instance rigid : RigidCategory (Z s).Algebra :=
  ((hopf_iff _).mp (ordinary s).hopf).some

abbrev second := scalarCentralizer s (Z s).toFunctor

def centerCoend : Universal (𝟭 (Z s).Algebra) (𝟭 (Z s).Algebra) :=
  moduleCoend (T := Z s) (second s)

theorem coend_object :
    (centerCoend s).obj.A =
      ⨁ fun i => (⨁ fun j => (V j)ᘁ ⊗ V i ⊗ V j)ᘁ ⊗ (𝟙_ C) ⊗ V i := rfl

theorem coend_action :
    (centerCoend s).obj.a =
      ((relative (T := Z s) (second s)).omega (𝟙_ C)).hom ≫
        (relative (T := Z s) (second s)).map (η (Z s).toFunctor) :=
  moduleCoend_action (T := Z s) (second s)

def coend_universal : IsColimit (centerCoend s).cowedge :=
  (centerCoend s).isColimit

end CatLib.HopfDouble.ScalarSum
