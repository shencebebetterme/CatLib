/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:34:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Dimension
public import CatLib.TensorCategory.Module.SeparableAlgebra
public import CatLib.TensorCategory.Pivotal.PairedTrace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Right module averaging preserves pivotal traces -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C) {A : C} [MonObj A]
local notation "D" => (Aᘁ : C)
local notation "E" => ((Aᘁ : C)ᘁ : C)

variable {V : C}

/-- Closing the free leg extracts the regular trace of the coefficient. -/
theorem free_trace (f : V ⟶ V ⊗ A) :
    p.leftTrace (f ▷ A ≫ (α_ V A A).hom ≫ V ◁ μ[A]) =
      p.leftTrace (f ≫ V ◁ regularTrace p A ≫ (ρ_ V).hom) := by
  let g := f ▷ A ≫ (α_ V A A).hom ≫ V ◁ μ[A]
  have close : (𝟙 V ⊗≫ V ◁ η_ A D ⊗≫ g ▷ D ⊗≫
      V ◁ (pivot p A ▷ D ≫ ε_ D E) ⊗≫ 𝟙 V) = f ≫ V ◁ regularTrace p A ≫ (ρ_ V).hom := by
    calc
      _ = 𝟙 V ⊗≫ (V ◁ η_ A D ≫ f ▷ (A ⊗ D)) ⊗≫
          V ◁ (μ[A] ▷ D) ⊗≫ V ◁ (pivot p A ▷ D ≫ ε_ D E) ⊗≫ 𝟙 V := by
        unfold g
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        dsimp [regularTrace,regularAction,tensorRightHomEquiv]
        monoidal
  have e := pivotalTrace_close_right p g
  change p.leftTrace g =
      η_ V (Vᘁ) ≫ (𝟙 V ⊗≫ V ◁ η_ A D ⊗≫ g ▷ D ⊗≫
        V ◁ (pivot p A ▷ D ≫ ε_ D E) ⊗≫ 𝟙 V) ▷ (Vᘁ : C) ≫
        pivot p V ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) at e
  rw [close,← Category.assoc _ (pivot p V ▷ _),← comp_whiskerRight] at e
  exact e

variable {p} (h : Nondegenerate p A) (M : RightModules A)

def separation : MonadSeparation (rightModuleMonad A) :=
  rightModuleSeparation (canonical h).comul (canonical_frobenius h) (canonical_normalized h)

def lift : M.A ⟶ M.A ⊗ A := (separation h).liftMap M

theorem lift_counit : lift h M ≫ M.A ◁ regularTrace p A ≫ (ρ_ M.A).hom = 𝟙 M.A := by
  let := canonical h
  have counit : (canonical h).comul ≫ A ◁ regularTrace p A = (ρ_ A).inv :=
    ComonObj.comul_counit A
  change (((ρ_ M.A).inv ≫ M.A ◁ η[A]) ≫ (M.A ◁ (canonical h).comul ≫
    (α_ M.A A A).inv) ≫ M.a ▷ A) ≫ _ = _
  simp only [Category.assoc]
  erw [← whisker_exchange_assoc,← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc (M.A) (canonical h).comul,counit]
  calc
    _ = ((ρ_ M.A).inv ≫ M.A ◁ η[A]) ≫ M.a := by monoidal
    _ = _ := M.unit

def project (g : M.A ⟶ M.A) : M ⟶ M :=
  ((separation h).freeRetract M).i ≫ (rightModuleMonad A).free.map g ≫
    ((separation h).freeRetract M).r

theorem project_trace (g : M.A ⟶ M.A) : p.leftTrace (project h M g).f = p.leftTrace g := by
  have lin : lift h M ▷ A ≫ (α_ M.A A A).hom ≫ M.A ◁ μ[A] = M.a ≫ lift h M :=
    (separation h).lift_linear M
  change p.leftTrace (lift h M ≫ g ▷ A ≫ M.a) = _
  rw [show p.leftTrace (lift h M ≫ g ▷ A ≫ M.a) = p.leftTrace ((g ▷ A ≫ M.a) ≫ lift h M) from
    pivotalEndTrace_cyclic p _ _,Category.assoc,← lin,← comp_whiskerRight_assoc,free_trace,
    Category.assoc,lift_counit,Category.comp_id]

end CatLib.FrobeniusPairing
