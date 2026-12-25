/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:07:19 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.Components


/-! # Bounds on the two representable presheaves
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Triangle
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

open CatLib.Kelly.Finite

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

attribute [local instance] action

theorem target_finite : Module.Finite R (A k R ⟶ A k R) := by
  let F : R →ₗ[R] (A k R ⟶ A k R) :=
    { toFun r := (Y k R).map (scalar k R r)
      map_add' r s := (Y k R).map_add (f := scalar k R r) (g := scalar k R s)
      map_smul' r s := (Y k R).map_comp (scalar k R r) (scalar k R s) }
  exact Module.Finite.of_surjective F (fun a => (Y k R).map_surjective a)

theorem source_finite : Module.Finite k (B k R ⟶ B k R) := by
  let F : k →ₗ[k] (B k R ⟶ B k R) := (Y k R).mapLinearMap k (X := S k R) (Y := S k R)
  exact Module.Finite.of_surjective F (fun a => (Y k R).map_surjective a)

theorem backwards (a : A k R ⟶ B k R) : a = 0 := by
  obtain ⟨f,rfl⟩ := (Y k R).map_surjective a
  have e : f = 0 := by change PUnit.{u+1} at f; cases f; rfl
  rw [e,Functor.map_zero]

theorem source_bounded : Bounded (B k R) where
  finite := by
    have : Subsingleton (A k R ⟶ B k R) :=
      ⟨fun a b => (backwards k R a).trans (backwards k R b).symm⟩
    infer_instance
  inj a _ := backwards k R a
  bound := ⟨ModuleCat.of k (B k R ⟶ B k R),source_finite k R,LinearMap.id,fun b hb =>
    ⟨0,(comp_zero).trans hb.symm⟩⟩

theorem target_bounded : Bounded (A k R) where
  finite := target_finite k R
  inj a ha := by
    obtain ⟨r,rfl⟩ := (Y k R).map_surjective a
    have h : arrow k R ≫ r = 0 :=
      (Y k R).map_injective (((Y k R).map_comp _ _).trans (ha.trans ((Y k R).map_zero _ _).symm))
    change R at r
    change 1 * r = 0 at h
    rw [one_mul] at h
    exact (congrArg (fun x : R => (Y k R).map (scalar k R x)) h).trans
      ((Y k R).map_zero _ _)
  bound := by
    refine ⟨ModuleCat.of k k,inferInstanceAs (Module.Finite k k),0,fun b _ => ?_⟩
    obtain ⟨r,rfl⟩ := (Y k R).map_surjective b
    refine ⟨(Y k R).map (scalar k R r),?_⟩
    rw [u,← Functor.map_comp]
    apply (Y k R).congr_map
    exact one_mul (M := R) r

end CatLib.Kelly.Triangle
