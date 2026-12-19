/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:39:33 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Evaluation
public import CatLib.TensorCategory.Deequivariantization.CentralModules

/-! # The induced commutative algebra in the center -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace TensorFunctor
open MonoidalLeftAction
open scoped MonoidalLeftAction
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "e" => a.counit.app (𝟙_ D)
open RelativeCenter RelativeHalfBraiding
variable [ProjectionFormula a]
local notation "U" => 𝟙_ (RelativeCenter F)
local notation "Z" => rightObj a U
local notation "B" => Mon.X (inducedUnitAlgebra (Sigma.snd (liftRight a)))

theorem lifted_one : (MonObj.one (X := B)).f = MonObj.one (X := A) := by
  apply (a.homEquiv _ _).symm.injective
  change F.map _ ≫ e = F.map _ ≫ e
  rw [one_counit]
  have t := congrArg RelativeCenter.Hom.f (one_counit (liftRight a).2)
  change F.map (MonObj.one (X := B)).f ≫ ((liftRight a).2.counit.app U).f = η F at t
  rw [liftRight_counit] at t
  exact t

theorem lifted_mul : (MonObj.mul (X := B)).f = MonObj.mul (X := A) := by
  apply (a.homEquiv _ _).symm.injective
  change F.map _ ≫ e = F.map _ ≫ e
  rw [mul_counit]
  have t := congrArg RelativeCenter.Hom.f (mul_counit (liftRight a).2)
  let p := ((liftRight a).2.counit.app U).f
  change F.map (MonObj.mul (X := B)).f ≫ p = δ F (R.obj (𝟙_ D)) (R.obj (𝟙_ D)) ≫
    (p ▷ F.obj (R.obj (𝟙_ D)) ≫ (𝟙_ D) ◁ p) ≫ (ρ_ (𝟙_ D)).hom at t
  rw [MonoidalCategory.tensorHom_def]
  unfold p at t
  rw [liftRight_counit] at t
  exact t

@[reassoc] theorem cross_unit_counit (X : C) :
    F.map ((Z).2.β X).hom ≫ δ F X (R.obj (𝟙_ D)) ≫ F.obj X ◁ e =
      δ F (R.obj (𝟙_ D)) X ≫ e ▷ F.obj X ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h := rightCrossing_counit a U X
  apply (cancel_epi (μ F (R.obj (𝟙_ D)) X)).mp
  rw [μ_δ_assoc]
  simpa only [mapCrossing_hom,assoc] using! h

@[reassoc] theorem leftAct_counit (V : D) :
    F.map (((Z).2.β (R.obj V)).hom ≫ act a V) ≫ a.counit.app V =
      δ F (R.obj (𝟙_ D)) (R.obj V) ≫ (e ⊗ₘ a.counit.app V) ≫ (λ_ V).hom := by
  rw [F.map_comp,assoc,act_counit,tensorHom_def',assoc, cross_unit_counit_assoc]
  rw [MonoidalCategory.tensorHom_def]
  simp only [assoc]
  monoidal

/-- The central structure uses the actual internal End multiplication. -/
scoped instance centralUnit : CentralMonObj (A) where
  half := (Z).2
  one X := by
    rw [← lifted_one]
    exact (MonObj.one (X := B)).comm X
  mul X := by
    rw [← lifted_mul]
    exact (MonObj.mul (X := B)).comm X
  comm := by
    apply (a.homEquiv _ _).symm.injective
    change F.map _ ≫ e = F.map _ ≫ e
    rw [mul_counit,← unitors_equal]
    exact leftAct_counit a _

end TensorFunctor
end CatLib
