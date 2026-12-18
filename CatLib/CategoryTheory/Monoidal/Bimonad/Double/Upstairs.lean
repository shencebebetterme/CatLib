/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:52:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Construction

/-! # Compatibility of the two free center constructions -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]
open Limits
namespace Relative
variable (P : Relative T.forget) [RigidCategory C] [RigidCategory T.Algebra]

theorem upstairs_map {M N : T.Algebra} (f : M ⟶ N) :
    (P.lifted.rel.map f).f = P.map f.f := by
  apply (P M.A).hom_ext
  intro A
  rw [P.natural]
  exact congrArg T.forget.map (P.lifted.rel.natural f A)

theorem upstairs_crossing (M N : T.Algebra) :
    (P.lifted.rel.crossing M N).f = P.crossing M.A N := by
  apply P.tensor_ext
  intro L
  erw [P.cross M.A L N]
  exact congrArg T.forget.map (P.lifted.rel.cross M L N)

theorem upstairs_mul (M : T.Algebra) :
    (P.lifted.rel.monad.μ.app M).f = P.monad.μ.app M.A := by
  apply (P (P M.A).obj).hom_ext
  intro N
  have l := congrArg T.forget.map
    (P.lifted.rel.counit_spec (P.lifted.rel.free.obj M) N)
  exact l.trans ((P.upstairs_crossing M N).trans (P.counit_spec (P.free.obj M.A) N).symm)

theorem unit_linear (M : T.Algebra) :
    T.map (P.monad.η.app M.A) ≫ (P.omega M.A).hom ≫ P.monad.map M.a =
      M.a ≫ P.monad.η.app M.A :=
  (P.lifted.rel.monad.η.app M).h

theorem mul_linear (M : T.Algebra) :
    T.map (P.monad.μ.app M.A) ≫ (P.omega M.A).hom ≫ P.monad.map M.a =
      ((P.omega (P.monad.obj M.A)).hom ≫
        P.monad.map ((P.omega M.A).hom ≫ P.monad.map M.a)) ≫ P.monad.μ.app M.A := by
  rw [← P.upstairs_mul]
  exact (P.lifted.rel.monad.μ.app M).h

theorem ordinary_mul (M : T.Algebra) :
    (P.lifted.monad.μ.app M).f = P.monad.μ.app M.A := by
  rw [← P.upstairs_mul]
  change (P.lifted.adjunction.counit.app (P.lifted.free.obj M)).f.f = _
  rw [Centralizer.adjunction,Adjunction.comp_counit_app]
  rw [Center.comp_f]
  let e := (RelativeCenter.equivIdentity T.Algebra).symm.toAdjunction
  have h : 𝟙 (P.upstairs.obj M) ≫ (e.counit.app (P.lifted.free.obj M)).f = 𝟙 _ :=
    congrArg (Center.forget T.Algebra).map (e.left_triangle_components (P.lifted.rel.free.obj M))
  rw [id_comp] at h
  erw [h,comp_id]
  rfl

theorem double_map {X Y : C} (f : X ⟶ Y) :
    P.double.map f = P.monad.map (T.map f) := P.upstairs_map (T.free.map f)

theorem double_mul (X : C) :
    P.double.μ.app X = P.monad.map ((P.omega (T.obj X)).hom ≫ P.monad.map (T.μ.app X)) ≫
      P.monad.μ.app (T.obj X) := by
  change (P.doubleAdjunction.counit.app (P.lifted.free.obj (T.free.obj X))).f.f = _
  rw [doubleAdjunction,Adjunction.comp_counit_app,Monad.adj_counit]
  change (P.lifted.rel.map (action (P.upstairs.obj (T.free.obj X)))).f ≫
      (P.lifted.monad.μ.app (T.free.obj X)).f = _
  rw [P.upstairs_map,P.ordinary_mul]
  rfl

end Relative
end CatLib.HopfDouble
