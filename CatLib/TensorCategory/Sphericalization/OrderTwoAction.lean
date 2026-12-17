/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:20:29 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SquareAction
public import CatLib.TensorCategory.Crossed.Trivial
public import Mathlib.Data.ZMod.Basic

/-! # The cyclic group action defining the spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCover
universe w
open CategoryTheory MonoidalCategory FusionCenter CategoricalGroupAction Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

/-- The group acting on the underlying category of the spherical cover. -/
abbrev CoverGroup := ULift.{w} (Multiplicative (ZMod 2))

/-- The generator of the group of order two. -/
def generator : CoverGroup.{w} := ⟨Multiplicative.ofAdd 1⟩

theorem eq_one_or_generator (g : CoverGroup.{w}) : g = 1 ∨ g = generator := by
  have eq : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  rcases eq g.down with h | h
  · exact Or.inl (ULift.ext h)
  · exact Or.inr (ULift.ext h)
@[simp] theorem generator_ne_one : generator.{w} ≠ 1 := by decide
@[simp] theorem generator_mul_generator : generator.{w} * generator = 1 := by decide

attribute [local instance] CategoricalGroupAction.trivial
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : 𝟭 C ≅ doubleDual C) (hp : FourthDualTensorCompatible (fourthSquare p))
    (u : NormalizedLift (𝟙_ C) ((fourthSquare p).app (𝟙_ C))) (hu : u.1 = doubleDualUnit)

/-- Both elements act by the identity on the underlying category. The generator
carries the square-root tensor comparison. -/
@[instance_reducible] def comparisonAction (g : CoverGroup.{w}) : (act C g).Monoidal :=
  if g = 1 then inferInstanceAs (𝟭 C).Monoidal else generatorMonoidal p hp u hu

private theorem comparisonAction_unit (g : CoverGroup.{w}) :
    letI := comparisonAction p hp u hu g
    ε (act C g) = if g = 1 then 𝟙 _ else (comparisonUnit p).hom := by
  rcases eq_one_or_generator g with rfl | rfl <;> rfl

private theorem comparisonAction_tensor (g : CoverGroup.{w}) (X Y : C) :
    letI := comparisonAction p hp u hu g
    μ (act C g) X Y = if g = 1 then 𝟙 _ else (comparisonTensor p X Y).hom := by
  rcases eq_one_or_generator g with rfl | rfl <;> rfl

/-- The two tensor comparisons compose according to the group law of order two. -/
@[instance_reducible] def squareMonoidalAction : MonoidalGroupAction CoverGroup.{w} C := by
  letI (g : CoverGroup.{w}) := comparisonAction p hp u hu g
  exact {
    mul_monoidal := fun g h => {
      unit := by
        change (ε (act C g) ≫ ε (act C h)) ≫ 𝟙 _ = ε (act C (g*h))
        simp only [comparisonAction_unit p hp u hu]
        rcases eq_one_or_generator g with rfl | rfl <;> rcases eq_one_or_generator h with rfl | rfl <;>
          simp [comparisonUnit_sq p u hu] <;> (try apply Category.comp_id)
      tensor := by
        intro X Y
        change (μ (act C g) X Y ≫ μ (act C h) X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (act C (g*h)) X Y
        simp only [comparisonAction_tensor p hp u hu]
        rcases eq_one_or_generator g with rfl | rfl <;> rcases eq_one_or_generator h with rfl | rfl <;>
          simp [comparisonTensor_sq p hp] <;> first | apply Category.id_comp | apply Category.comp_id }
    one_monoidal := {
      unit := by
        change ε (act C (1 : CoverGroup.{w})) ≫ 𝟙 _ = 𝟙 _
        simp [comparisonAction_unit p hp u hu]
      tensor := by
        intro X Y
        change μ (act C (1 : CoverGroup.{w})) X Y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
        simp [comparisonAction_tensor p hp u hu]; rfl } }

/-- The order-two action is linear over every field acting on the category. -/
@[instance_reducible] def squareTensorAction (k : Type*) [Field k] [Preadditive C] [Linear k C] :
    TensorGroupAction k CoverGroup.{w} C where
  toMonoidalGroupAction := squareMonoidalAction p hp u hu
  linear _ := inferInstanceAs ((𝟭 C).Linear k)

end CatLib.SphericalCover
