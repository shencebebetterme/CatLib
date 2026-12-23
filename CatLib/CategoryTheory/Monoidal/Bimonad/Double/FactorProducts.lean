/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:51:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double

/-! # The two ordered products of the factors of the double -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Relative
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Bimonad
open MonadAlgebras
variable {T : Monad C} [IsBimonad T] [RigidCategory C] [RigidCategory T.Algebra]
  (P : Relative T.forget)
open scoped Centralizer
local notation "D" => Relative.double P

theorem product_reverse (X : C) :
    P.unit (T.obj (P X).obj) ≫ (D).map (P.map (T.η.app X)) ≫ (D).μ.app X =
      (P.omega X).hom := by
  let M := P.lifted.free.obj (T.free.obj X)
  have h : P.unit (T.obj ((D).obj X)) ≫ (D).μ.app X =
      (P.omega (T.obj X)).hom ≫ P.map (T.μ.app X) :=
    P.recover_action M
  rw [P.double_map]
  erw [P.unit_natural_assoc,h]
  exact P.law.toLifting.free_cell X

theorem product_forward (X : C) :
    P.map (T.η.app (T.obj X)) ≫ (D).map (P.unit (T.obj X)) ≫ (D).μ.app X =
      𝟙 ((D).obj X) := by
  let M := P.lifted.free.obj (T.free.obj X)
  have h : P.map (T.η.app ((D).obj X)) ≫ (D).μ.app X =
      P.counit (P.free.obj (T.obj X)) := by
    refine (P.recover_central M).trans ?_
    apply (P ((D).obj X)).hom_ext
    intro L
    erw [P.counit_spec (P.free.obj (T.obj X))]
    exact (congrArg T.forget.map (P.lifted.rel.counit_spec (restricted M) L)).trans
      (P.upstairs_crossing (T.free.obj X) L)
  rw [P.double_map]
  erw [← assoc,← P.map_comp,← T.unit_naturality C (P.unit _),P.map_comp,assoc,h,P.map_counit]
  rfl

omit [MonoidalCategory C] in
theorem transport_product {B S : Monad C} (e : B ⟶ S)
    {X Y W : C} (f : X ⟶ B.obj Y) (g : Y ⟶ B.obj W) :
    (f ≫ B.map g ≫ B.μ.app W) ≫ e.app W =
      (f ≫ e.app Y) ≫ S.map (g ≫ e.app W) ≫ S.μ.app W := by
  rw [assoc,assoc,e.app_μ,assoc,← B.map_comp_assoc,e.naturality_assoc,assoc]

end CatLib.HopfDouble.Relative
