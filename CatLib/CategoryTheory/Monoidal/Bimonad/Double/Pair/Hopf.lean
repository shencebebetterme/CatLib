/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:45:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Bimonad
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Antipodes
public import CatLib.CategoryTheory.Monoidal.Bimonad.FusionRigidity

/-! # The double of a Hopf pair is Hopf -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : Monad T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000
variable (P : Centralizer (cross Q.toFunctor))
local notation "p₀" => lifted P
local notation "H" => Cross.product T Q
open Centralizer
variable [IsBimonad Q]

theorem double_left (s : RightAntipode Q) : LeftFusionInvertible (double P) := by
  apply Cross.left_product
  · exact (leftFusion_iff T).mpr fun X M => leftOperator_iso X M
  · exact (left_unary_iff _).mp ⟨(lifted P).antipodeR s⟩

theorem double_right (s : LeftAntipode Q) : RightFusionInvertible (double P) := by
  apply Cross.right_product
  · exact (rightFusion_iff T).mpr fun M X => rightOperator_iso M X
  · exact (right_unary_iff _).mp ⟨(lifted P).antipodeL s⟩

theorem double_hopf (l : LeftFusionInvertible Q) (r : RightFusionInvertible Q) :
    LeftFusionInvertible (double P) ∧ RightFusionInvertible (double P) :=
  ⟨double_left P ((right_unary_iff Q).mpr r).some,
    double_right P ((left_unary_iff Q).mpr l).some⟩

end Pair
end CatLib.HopfDouble
