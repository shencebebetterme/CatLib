/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:38:19 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Lift

/-! # Evaluating the algebra and action of the right adjoint -/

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

@[reassoc] theorem one_counit : F.map (MonObj.one (X := A)) ≫ e = η F := by
  let := leftAction F
  let h := unitInternalHom a (𝟙_ D)
  have t := (h.homEquiv (X := 𝟙_ C)).apply_symm_apply (λₗ[C] (𝟙_ D)).hom
  change (ρ_ (F.obj (𝟙_ C))).hom ≫ (F.map (MonObj.one (X := A)) ≫ e) ≫ 𝟙 _ =
    η F ▷ (𝟙_ D) ≫ (λ_ _).hom at t
  rw [comp_id,unitors_equal,rightUnitor_naturality] at t
  exact (cancel_epi (ρ_ _).hom).mp t

def act (V : D) : R.obj V ⊗ A ⟶ R.obj V :=
  letI := leftAction F
  ModuleInternalHom.composition (unitInternalHom a V)
    (unitInternalHom a (𝟙_ D)) (unitInternalHom a V)

@[reassoc] theorem act_counit (V : D) :
    F.map (act a V) ≫ a.counit.app V =
      δ F (R.obj V) (R.obj (𝟙_ D)) ≫ (a.counit.app V ⊗ₘ e) ≫ (ρ_ V).hom := by
  let := leftAction F
  let Z := R.obj V
  let W := R.obj (𝟙_ D)
  have t := ModuleInternalHom.composition_eval (unitInternalHom a V)
    (unitInternalHom a (𝟙_ D)) (unitInternalHom a V)
  simp only [unitInternalHom_eval] at t
  change F.map (act a V) ▷ (𝟙_ D) ≫ (ρ_ (F.obj Z)).hom ≫ a.counit.app V =
    (δ F Z W ▷ (𝟙_ D) ≫ (α_ _ _ _).hom) ≫
      F.obj Z ◁ ((ρ_ (F.obj W)).hom ≫ e) ≫ (ρ_ _).hom ≫ a.counit.app V at t
  rw [rightUnitor_naturality_assoc] at t
  apply (cancel_epi (ρ_ (F.obj (Z ⊗ W))).hom).mp
  erw [t]
  simp only [whiskerLeft_comp,tensorHom_def',assoc]
  monoidal

@[reassoc] theorem mul_counit :
    F.map (MonObj.mul (X := A)) ≫ e =
      δ F (R.obj (𝟙_ D)) (R.obj (𝟙_ D)) ≫ (e ⊗ₘ e) ≫ (ρ_ (𝟙_ D)).hom :=
  act_counit a (𝟙_ D)

end TensorFunctor
end CatLib
