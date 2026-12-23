/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:50:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.DoubleCoefficient

/-! # The unit and counit factors in the R-matrix diagram -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Braided.Double
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Bimonad
variable [BraidedCategory C] [RigidCategory C] (p : Universal (𝟭 C) (𝟭 C)) (A : C) [HopfObj A]
open scoped Centralizer MonObj ComonObj HopfObj
local notation "R" => RightAlgebra.action A
local notation "U" => tensorCoend p A
local notation "H" => Universal.obj p
local notation "K" => Aᘁ ⊗ H
local notation "D" => carrier p A

def dualCounit : 𝟙_ C ⟶ Aᘁ :=
  η_ A (Aᘁ) ≫ ε[A] ▷ Aᘁ ≫ (λ_ _).hom

def coendUnit : 𝟙_ C ⟶ H := p.part.app (𝟙_ C) ≫ (λ_ _).hom

theorem unit_formula :
    Insert.unit A (U) = (λ_ (𝟙_ C)).inv ≫ (dualCounit A ⊗ₘ coendUnit p) := by
  unfold Insert.unit
  erw [tensor_coaction]
  change (_ ≫ _ ≫ _) ≫ ((𝟙_ C) ◁ ε[A] ≫ (ρ_ (𝟙_ C)).hom) ▷ (K) ≫ _ = _
  rw [dualCounit,coendUnit,MonoidalCategory.tensorHom_def']
  monoidal

theorem first_formula :
    Insert.first A (U) ≫ (objectIso p A).hom =
      (ρ_ A).inv ≫ A ◁ ((λ_ (𝟙_ C)).inv ≫ (dualCounit A ⊗ₘ coendUnit p)) := by
  rw [Insert.first,unit_formula]
  change _ ≫ (λ_ A).hom ▷ (K) = _
  monoidal

theorem second_formula :
    Insert.second A (U) ≫ (objectIso p A).hom =
      (λ_ (K)).inv ≫ η[A] ▷ (K) := by
  change ((λ_ (K)).inv ≫ ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η[A]) ▷ (K)) ≫
    (λ_ A).hom ▷ (K) = _
  monoidal

theorem diagram :
    coefficient p A ≫ ((objectIso p A).hom ⊗ₘ (objectIso p A).hom) =
      Coefficient.counit p ▷ H ≫ (λ_ H).hom ≫ create p A ≫
        (((ρ_ A).inv ≫ A ◁ ((λ_ (𝟙_ C)).inv ≫ (dualCounit A ⊗ₘ coendUnit p))) ⊗ₘ
          ((λ_ (K)).inv ≫ η[A] ▷ (K))) := by
  unfold coefficient
  simp only [assoc,tensorHom_comp_tensorHom,first_formula,second_formula]

end CatLib.HopfDouble.Braided.Double
