/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:08:41 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDepth.Summands
public import CatLib.TensorCategory.Module.SeparableFunctor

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

@[instance_reducible] def basicAlg : MonObj (basic X) where
  one := ObjectProperty.homMk η[X]
  mul := ObjectProperty.homMk μ[X]
  one_mul := by apply ObjectProperty.hom_ext; exact MonObj.one_mul X
  mul_one := by apply ObjectProperty.hom_ext; exact MonObj.mul_one X
  mul_assoc := by apply ObjectProperty.hom_ext; exact MonObj.mul_assoc X

theorem basic_separable (h : IsSeparableAlgebraObject X) :
    letI := basicAlg X
    IsSeparableAlgebraObject (basic X) := by
  let := basicAlg X
  obtain ⟨s,⟨l,r⟩,t⟩ := h
  refine ⟨ObjectProperty.homMk s,⟨?_,?_⟩,?_⟩ <;> apply ObjectProperty.hom_ext
  · exact l
  · exact r
  · exact t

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
