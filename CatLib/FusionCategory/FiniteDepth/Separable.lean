/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:08:41 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDepth.Summands
public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.TensorCategory.Module.SeparableSubcategory

/-! # Lifting a separable algebra structure to the power envelope -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteDepth
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open MonObj
variable {C : Type*} [Category.{0} C] [MonoidalCategory C] (X : C) [MonObj X]

@[instance_reducible] def basicAlg : MonObj (basic X) :=
  restrictMonObj (summand X) (A := X) (basic X).property

theorem basic_separable (h : IsSeparableAlgebraObject X) :
    letI := basicAlg X
    IsSeparableAlgebraObject (basic X) :=
  h.restrict (summand X) (basic X).property

variable [Preadditive C] [MonoidalPreadditive C]

@[instance_reducible] def algebra : MonObj (tensorGenerator X) := by
  let := basicAlg X
  exact (Mat_.embedding (Part X)).monObjObj (basic X)

theorem separable (h : IsSeparableAlgebraObject X) :
    letI := algebra X
    IsSeparableAlgebraObject (tensorGenerator X) := by
  let := basicAlg X
  exact (basic_separable X h).map (Mat_.embedding (Part X)) (basic X)

end CatLib.FiniteDepth
