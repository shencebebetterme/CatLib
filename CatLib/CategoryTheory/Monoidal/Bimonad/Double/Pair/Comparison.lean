/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:46:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Law
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.PreserveColimits
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OplaxCenter
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Strict

/-! # Algebras over the double of a pair -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : T.Algebra ⥤ T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000
open Functor.OplaxMonoidal
variable [Q.OplaxMonoidal] (P : Centralizer (cross Q))
open Limits
local notation "Z₁" => Centralizer.oplaxMonad (lifted P)

abbrev comparison := Monad.comparison (T.adj.comp (Z₁).adj)

instance comparison_iso : (comparison P).IsIso :=
  Cross.product_iso T (Z₁) fun f g _ =>
    inferInstanceAs (PreservesColimit (parallelPair f g) (lifted P).functor)

def iso : IsoCat (double P).Algebra (Centralizer.Object Q) :=
  (comparison P).asIsomorphism.symm.trans (lifted P).centerIso

theorem over : (iso P).functor ⋙ Centralizer.Object.forget Q ⋙ T.forget = (double P).forget := by
  change (comparison P).asIsomorphism.inverse ⋙ (comparison P).asIsomorphism.functor ⋙
    (double P).forget = _
  rw [← Functor.assoc,IsoCat.counit_eq,Functor.id_comp]

theorem comparison_center : (comparison P) ⋙ (iso P).functor = (lifted P).toCenter := by
  change (comparison P).asIsomorphism.functor ⋙ (comparison P).asIsomorphism.inverse ⋙
    (lifted P).toCenter = _
  rw [← Functor.assoc, ← IsoCat.unit_eq, Functor.id_comp]

variable (V : (lifted P).oplaxMonad.Algebra)

theorem comparison_action :
    ((comparison P).obj V).a = P.map V.A.a ≫ V.a.f := by
  change ((T.adj.comp (Z₁).adj).counit.app V).f.f = _
  rw [Adjunction.comp_counit_app,Monad.adj_counit,Monad.adj_counit,Monad.Algebra.comp_f]
  exact congrArg (· ≫ V.a.f) (lifted_map (T.free.obj V.A.A) P (action V.A))

theorem recover_action :
    P.unit (T.obj V.A.A) ≫ ((comparison P).obj V).a = V.A.a := by
  have h : P.unit V.A.A ≫ V.a.f = 𝟙 _ := by
    erw [← lifted_unit P V.A]
    exact congrArg T.forget.map V.unit
  rw [comparison_action,P.unit_natural_assoc,h,comp_id]

theorem recover_central :
    P.map (T.η.app V.A.A) ≫ ((comparison P).obj V).a = V.a.f := by
  erw [comparison_action,← assoc,← P.functor.map_comp,V.A.unit,P.functor.map_id,id_comp]

theorem recover_crossing (N : T.Algebra) :
    (P V.A.A).part.app N.A ≫
      ((Q.map (action N)).f ⊗ₘ (P.map (T.η.app V.A.A) ≫ ((comparison P).obj V).a)) =
      (((lifted P).toCenter.obj V).p.app N).f := by
  rw [recover_central,MonoidalCategory.tensorHom_def,← assoc]
  rfl

end Pair
end CatLib.HopfDouble
