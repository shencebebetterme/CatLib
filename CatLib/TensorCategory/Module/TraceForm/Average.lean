/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:32:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Reflection
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Averaging regular module endomorphisms without changing the trace -/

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

variable (f : 𝟙_ C ⟶ A)

def leftProduct : A ⟶ A := (λ_ A).inv ≫ f ▷ A ≫ μ[A]

omit [RightRigidCategory C] in
theorem product_right_linear :
    μ[A] ≫ leftProduct f = leftProduct f ▷ A ≫ μ[A] := by
  dsimp [leftProduct]
  rw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc]
  calc
    _ = 𝟙 (A ⊗ A) ⊗≫ f ▷ A ▷ A ⊗≫ A ◁ μ[A] ≫ μ[A] := by monoidal
    _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal

theorem product_trace : p.leftTrace (leftProduct f) = f ≫ regularTrace p A := by
  change η_ A D ≫ (leftProduct f ≫ pivot p A) ▷ D ≫ ε_ D E = _
  dsimp [regularTrace,regularAction,tensorRightHomEquiv,leftProduct]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc,← whisker_exchange_assoc]
  monoidal

variable {p} (h : Nondegenerate p A)
set_option quotPrecheck false
local notation "s" => (canonical h).comul

/-- Average over the left action. -/
def average (g : A ⟶ A) : A ⟶ A := s ≫ A ◁ g ≫ μ[A]

theorem average_left (g : A ⟶ A) :
    μ[A] ≫ average h g = A ◁ average h g ≫ μ[A] := by
  unfold average
  rw [← Category.assoc,(canonical_frobenius h).1]
  simp only [Category.assoc,whiskerLeft_comp]
  rw [← whisker_exchange_assoc,← associator_inv_naturality_right_assoc,MonObj.mul_assoc_flip]

theorem average_right {g : A ⟶ A} (lin : μ[A] ≫ g = g ▷ A ≫ μ[A]) :
    μ[A] ≫ average h g = average h g ▷ A ≫ μ[A] := by
  unfold average
  rw [← Category.assoc,(canonical_frobenius h).2]
  simp only [Category.assoc,comp_whiskerRight]
  rw [← whiskerLeft_comp_assoc,lin,whiskerLeft_comp,Category.assoc,
    MonObj.mul_assoc,associator_naturality_middle_assoc]

theorem cup_right : η[A] ≫ s ≫ toDual (regularTrace p A) ▷ A = rotationCup p A := by
  let := canonical h
  let := reversePairing p A
  have e := comul_right p (canonical_frobenius h) (trace_symmetric p)
  change η[A] ≫ (s ≫ toDual (canonical h).counit ▷ A) = _
  rw [e]
  change η[A] ≫ ((λ_ A).inv ≫ η_ D A ▷ A ≫ (α_ D A A).hom ≫ D ◁ μ[A]) = η_ D A
  rw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc]
  calc
    _ = η_ D A ⊗≫ D ◁ (A ◁ η[A] ≫ μ[A]) := by monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

theorem average_trace (g : A ⟶ A) :
    η[A] ≫ average h g ≫ regularTrace p A = p.rightTrace g := by
  rw [average,Category.assoc,Category.assoc,← toDual_evaluation,
    whisker_exchange_assoc,← Category.assoc (s),← Category.assoc]
  rw [cup_right h]
  rfl

end CatLib.FrobeniusPairing
