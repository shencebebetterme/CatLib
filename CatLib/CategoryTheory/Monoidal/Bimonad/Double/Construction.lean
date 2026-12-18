/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:50:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Lift
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Monad
public import CatLib.CategoryTheory.Monoidal.Bimonad.BraidedComparison
public import CatLib.FusionCategory.Center.Rigid

/-! # The double of a centralizable Hopf monad -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]
open Limits
open scoped Centralizer
namespace Relative
variable (P : Relative T.forget) [RigidCategory C] [RigidCategory T.Algebra]

abbrev doubleAdjunction := T.adj.comp P.lifted.adjunction

abbrev double := P.doubleAdjunction.toMonad

theorem double_obj (X : C) : P.double.obj X = (P (T.obj X)).obj := rfl

theorem double_hopf : Hopf P.double :=
  letI : RigidCategory (Center T.Algebra) := FusionCenter.centerRigid
  hopf_of_adjunction P.doubleAdjunction

instance double_monadic : (Monad.comparison P.doubleAdjunction).IsEquivalence := by
  let _ := (adjointData T).2.isLeftAdjoint
  exact beck P.doubleAdjunction

def matrix : RMatrix P.double := comparisonMatrix P.doubleAdjunction

def centerEquivalence : Center T.Algebra ≌ P.double.Algebra :=
  (Monad.comparison P.doubleAdjunction).asEquivalence

@[instance_reducible]
def braided : letI := P.matrix.braiding
              P.centerEquivalence.functor.Braided :=
  comparisonBraided P.doubleAdjunction

theorem over_base :
    P.centerEquivalence.functor ⋙ P.double.forget = Center.forget T.Algebra ⋙ T.forget := rfl

theorem double_unit (X : C) :
    P.double.η.app X = T.η.app X ≫ P.unit (T.obj X) := by
  change P.doubleAdjunction.unit.app X = _
  rw [doubleAdjunction,Adjunction.comp_unit_app,Monad.adj_unit,Centralizer.adjunction,
    Adjunction.comp_unit_app]
  change T.η.app X ≫ T.forget.map (P.lifted.rel.unit (T.free.obj X) ≫ 𝟙 _) = _
  rw [comp_id]
  rfl

end Relative

namespace Centralizer
variable [RigidCategory C] (Q : Centralizer (𝟭 C))

abbrev monad := Q.adjunction.toMonad

theorem hopf : Hopf Q.monad :=
  letI : RigidCategory (Center C) := FusionCenter.centerRigid
  hopf_of_adjunction Q.adjunction

def matrix : RMatrix Q.monad := comparisonMatrix Q.adjunction

def centerEquivalence : Center C ≌ Q.monad.Algebra := (Monad.comparison Q.adjunction).asEquivalence

@[instance_reducible]
def braided : letI := Q.matrix.braiding
              Q.centerEquivalence.functor.Braided :=
  comparisonBraided Q.adjunction

end Centralizer
end CatLib.HopfDouble
