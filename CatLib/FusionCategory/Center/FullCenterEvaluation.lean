/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:41:08 +08:00
-/
module

public import CatLib.FusionCategory.Center.StableKernel
public import CatLib.TensorCategory.Module.FusionInternalHom

/-! # Evaluating the full center at a module -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ModuleInternalHom FusionCenter
open scoped MonoidalLeftAction MonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A : C} [MonObj A] (P : FullCenter A)
local notation "M" => RightModules A
local notation "Z" => Sigma.fst P.obj

variable {m : RightModules A} {H : C} (r : ModuleInternalHom C m m H)

private theorem evaluation {X : C} (g : X ⟶ H) :
    r.homEquiv g = g ⊵ₗ m ≫ r.eval := r.homEquiv_eq g

def component : P.obj.1 ⟶ H :=
  r.homEquiv.symm (operationHom P.map P.central m)

@[reassoc] theorem component_eval :
    P.component r ⊵ₗ m ≫ r.eval = operationHom P.map P.central m := by
  rw [← evaluation]
  exact r.homEquiv.apply_symm_apply _

/-- Multiplication is internal composition of operations. -/
def componentHom : (Center.forget C).mapMon.obj (Mon.mk P.obj) ⟶ endAlgebra r where
  hom := P.component r
  isMonHom_hom := {
    one_hom := by
      change (𝟙 _ ≫ η[P.obj].f) ≫ P.component r = identity r
      apply r.homEquiv.injective
      rw [Category.id_comp,evaluation,evaluation,comp_actionHomLeft,
        Category.assoc,component_eval,identity_eval,← operationHom_precomp]
      have eq : η[P.obj].f ≫ P.map = η[A] := P.fac ..
      simpa only [eq] using operationHom_unit (A := A) m
    mul_hom := by
      change (𝟙 _ ≫ μ[P.obj].f) ≫ P.component r =
        (P.component r ⊗ₘ P.component r) ≫ composition r r r
      apply r.homEquiv.injective
      rw [Category.id_comp,evaluation,evaluation,comp_actionHomLeft,
        Category.assoc,component_eval,← operationHom_precomp]
      have eq : μ[P.obj].f ≫ P.map = product P.map P.map := P.fac ..
      have u : operationHom (μ[P.obj].f ≫ P.map) (precomp μ[P.obj] P.central) m =
          (αₗ (Z) (Z) m).hom ≫ (Z) ⊴ₗ operationHom P.map P.central m ≫ operationHom P.map P.central m := by
        simpa only [eq] using operationHom_product P.map P.map P.central P.central m
      rw [u,comp_actionHomLeft,Category.assoc,composition_eval,MonoidalCategory.tensorHom_def',
        comp_actionHomLeft,Category.assoc]
      simp [whiskerRight_actionHomLeft,-actionHomLeft_action,Category.assoc]
      rw [← action_exchange_assoc,component_eval,← actionHomRight_comp_assoc,component_eval]
  }

end CatLib.FullCenter
