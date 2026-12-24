/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:42:54 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularTest

/-! # Precomposition and the first face in regular coordinates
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

theorem universal_map {W W' : D} (g : W ⟶ W') (x : V.obj W) :
    (V.map (U.map (L.map g))).hom.lTensor H (r.universal W x) =
      r.universal W' (V.map g x) := by
  unfold universal
  rw [LinearMap.comp_apply, r.natural, LinearMap.comp_apply]
  have h := congrArg (fun f => V.map f) (a.unit.naturality g)
  rw [V.map_comp, V.map_comp] at h
  exact congrArg (r.coaction (L.obj W')).coact
    (congrArg (fun f : V.obj W ⟶ V.obj (U.obj (L.obj W')) => f x) h.symm)

theorem universal_counit (x : M X) :
    (V.map (U.map (a.counit.app X))).hom.lTensor H (r.universal (U.obj X) x) =
      (r.coaction X).coact x := by
  unfold universal
  erw [LinearMap.comp_apply, r.natural (a.counit.app X)]
  have h := congrArg (fun f => V.map f) (a.right_triangle_components X)
  rw [V.map_comp, V.map_id] at h
  exact congrArg (r.coaction X).coact (congrArg (fun f : M X ⟶ M X => f x) h)

theorem value_free {X' : C} (g : U.obj X' ⟶ U.obj X)
    (f : T (n+1) X ⟶ Y) (x : M X') :
    r.value n X' Y (((P) n).map (L.map g) ≫ f) x =
      r.value n X Y f (V.map g x) := by
  induction n generalizing X X' with
  | zero =>
    rw [value_zero, value_zero, U.map_comp, V.map_comp]
    have h := congrArg (fun t => V.map t) (a.unit.naturality g)
    rw [V.map_comp, V.map_comp] at h
    exact congrArg (V.map (U.map f)) (congrArg
      (fun t : M X' ⟶ V.obj (U.obj (L.obj (U.obj X))) => t x) h.symm)
  | succ n ih =>
    have h : r.value n ((G).obj X') Y (((P) (n+1)).map (L.map g) ≫ f) =
        r.value n ((G).obj X) Y f ∘ₗ (V.map (U.map (L.map g))).hom :=
      LinearMap.ext (ih ((G).obj X) (X' := (G).obj X') (U.map (L.map g)) f)
    erw [value_succ, value_succ, h, LinearMap.lTensor_comp_apply, r.universal_map g]

theorem value_map {X' : C} (g : X' ⟶ X)
    (f : T (n+1) X ⟶ Y) (x : M X') :
    r.value n X' Y (((P) (n+1)).map g ≫ f) x =
      r.value n X Y f (V.map (U.map g) x) :=
  r.value_free n X Y (X' := X') (U.map g) f x

/-- The first face uses the coaction of the source coefficient. -/
theorem first (f : T (n+1) X ⟶ Y) (x : M X) :
    r.value (n+1) X Y (((P) (n+1)).map (a.counit.app X) ≫ f) x =
      (r.value n X Y f).lTensor H ((r.coaction X).coact x) := by
  have h : r.value n ((G).obj X) Y (((P) (n+1)).map (a.counit.app X) ≫ f) =
      r.value n X Y f ∘ₗ (V.map (U.map (a.counit.app X))).hom :=
    LinearMap.ext (r.value_map n X Y (a.counit.app X) f)
  erw [value_succ, h, LinearMap.lTensor_comp_apply, r.universal_counit X]

end RegularTest

end CatLib.DavydovYetter.Hopf
