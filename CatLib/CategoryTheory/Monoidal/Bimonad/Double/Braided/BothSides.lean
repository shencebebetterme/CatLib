/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:26:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.AlgebraDouble
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.SwitchCenter

/-! # Both sides of the braided comparison for the double -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
open Bimonad
open scoped Centralizer HopfObj
variable [BraidedCategory C] [RigidCategory C] (p : Universal (𝟭 C) (𝟭 C))
  (A : C) [HopfObj A] [IsIso 𝒮[A]]
namespace Double


local notation "T₀" => Augmented.T (RightAlgebra.action A)

structure Presentation (V : Augmented C) where
  comparison : IsoCat (Center (T₀).Algebra) V.T.Algebra
  matrix : RMatrix V.T
  braided : letI := matrix.braiding
            comparison.functor.Braided
  over : comparison.functor ⋙ V.T.forget = Center.forget (T₀).Algebra ⋙ (T₀).forget

local instance : HopfObj (carrier p A) := algebra p A
local instance : IsIso 𝒮[carrier p A] := invertible p A

local notation "D₀" => carrier p A
local notation "R" => Augmented.T (RightAlgebra.action (D₀))
local notation "L" => Augmented.T (CentralBialg.realize (CentralBialg.ofBraided (D₀)))

def presentation : Presentation A (RightAlgebra.action (D₀)) :=
  (modules_eq p A) ▸ (⟨iso p A,matrix p A,braided p A,over p A⟩ : Presentation A (modules p A))

@[instance_reducible]
def rightBraiding : BraidedCategory (R).Algebra :=
  (presentation p A).matrix.braiding

@[instance_reducible]
def leftBraiding : BraidedCategory (L).Algebra :=
  Switch.leftBraiding (D₀) (rightBraiding p A)

def leftIso : IsoCat (L).Algebra (R).Algebra := Switch.directIso (D₀)

@[instance_reducible]
def left_braided :
    letI := rightBraiding p A
    letI := leftBraiding p A
    (leftIso p A).functor.Braided :=
  Switch.direct_braided (D₀) (rightBraiding p A)

local notation "M" => Monad.Algebra (Augmented.T (CentralBialg.realize (CentralBialg.ofBraided A)))

def mirrored : IsoCat (Center (M)) (R).Algebra :=
  (Switch.centerIso A).trans (presentation p A).comparison

@[instance_reducible]
def mirrored_braided :
    letI := reverseBraiding (Center (M))
    letI := rightBraiding p A
    (mirrored p A).functor.Braided := by
  letI := reverseBraiding (Center (M))
  letI := rightBraiding p A
  letI := Switch.center_braided A
  letI := (presentation p A).braided
  change (Switch.center A ⋙ (presentation p A).comparison.functor).Braided
  infer_instance

def rightCenter : IsoCat (Center (M)ᴹᵒᵖ)ᴹᵒᵖ (R).Algebra :=
  (Switch.rightCenterIso A).trans (presentation p A).comparison

@[instance_reducible]
def rightCenter_braided :
    letI := rightBraiding p A
    (rightCenter p A).functor.Braided := by
  letI := rightBraiding p A
  letI := (presentation p A).braided
  change (Switch.rightCenter A ⋙ (presentation p A).comparison.functor).Braided
  infer_instance

end Double
end Braided
end CatLib.HopfDouble
