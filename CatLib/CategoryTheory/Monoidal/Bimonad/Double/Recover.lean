/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:59:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Strict

/-! # Recovering the two actions and the crossing of a double module -/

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

variable (V : Center T.Algebra)

abbrev restricted : RelativeCenter (𝟭 T.Algebra) := (RelativeCenter.restrict (𝟭 T.Algebra)).obj V

def underlyingAction : (P V.1.A).obj ⟶ V.1.A := (P.lifted.rel.counit (restricted V)).f

theorem counit_f : (P.lifted.adjunction.counit.app V).f.f = P.underlyingAction V := by
  let e := (RelativeCenter.equivIdentity T.Algebra).symm.toAdjunction
  have h : ((e.counit.app V).f).f = 𝟙 V.1.A := by
    have q : 𝟙 V.1 ≫ (e.counit.app V).f = 𝟙 V.1 :=
      congrArg (RelativeCenter.forget (𝟭 T.Algebra)).map
        (e.right_triangle_components V)
    rw [id_comp] at q
    exact congrArg T.forget.map q
  rw [Centralizer.adjunction,Adjunction.comp_counit_app,Center.comp_f,Monad.Algebra.comp_f]
  erw [h,comp_id]
  rfl

theorem comparison_action :
    (P.comparison.obj V).a = P.map V.1.a ≫ P.underlyingAction V := by
  change (P.doubleAdjunction.counit.app V).f.f = _
  rw [doubleAdjunction,Adjunction.comp_counit_app,Monad.adj_counit,Center.comp_f,
    Monad.Algebra.comp_f,P.counit_f]
  exact congrArg (· ≫ P.underlyingAction V) (P.upstairs_map (action V.1))

theorem recover_action :
    P.unit (T.obj V.1.A) ≫ (P.comparison.obj V).a = V.1.a := by
  have h : P.unit V.1.A ≫ P.underlyingAction V = 𝟙 _ :=
    congrArg T.forget.map (P.lifted.rel.unit_counit (restricted V))
  rw [P.comparison_action,P.unit_natural_assoc,h,comp_id]

theorem recover_central :
    P.map (T.η.app V.1.A) ≫ (P.comparison.obj V).a = P.underlyingAction V := by
  erw [P.comparison_action,← assoc,← P.map_comp,V.1.unit,P.map_id,id_comp]

theorem recover_crossing (M : T.Algebra) :
    (P V.1.A).part.app M ≫ M.A ◁ (P.map (T.η.app V.1.A) ≫ (P.comparison.obj V).a) =
      (V.2.β M).hom.f := by
  rw [P.recover_central]
  exact congrArg T.forget.map (P.lifted.rel.counit_spec (restricted V) M)

end Relative

theorem crossing_formula [RigidCategory C] [RigidCategory T.Algebra]
    (Q : Centralizer T.toFunctor) (V : Center T.Algebra) (M : T.Algebra) :
    (Q V.1.A).part.app M.A ≫
      (M.a ⊗ₘ ((relative Q).map (T.η.app V.1.A) ≫ ((relative Q).comparison.obj V).a)) =
      (V.2.β M).hom.f := by
  rw [tensorHom_def,← assoc]
  exact (relative Q).recover_crossing V M

end CatLib.HopfDouble
