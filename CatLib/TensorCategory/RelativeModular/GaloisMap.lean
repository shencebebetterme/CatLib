/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:17:19 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Interchange

/-! # The Galois map and its inverse in a monoidal category -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

variable {H : C} [MonObj H] [ComonObj H]

def act (f : H ⟶ H) : H ⊗ H ⟶ H := H ◁ f ≫ μ[H]

def step (f : H ⟶ H) : H ⊗ H ⟶ H ⊗ H :=
  H ◁ Δ[H] ≫ (α_ H H H).inv ≫ act f ▷ H

omit [ComonObj H] in
theorem act_mul (f g : H ⟶ H) :
    act f ▷ H ≫ act g =
      (α_ H H H).hom ≫ H ◁ ((f ⊗ₘ g) ≫ μ[H]) ≫ μ[H] := by
  unfold act
  rw [comp_whiskerRight,assoc,← whisker_exchange_assoc (μ[H]) g,MonObj.mul_assoc,
    MonoidalCategory.tensorHom_def]
  monoidal

theorem step_mul (f g : H ⟶ H) :
    step f ≫ step g = step (Δ[H] ≫ (f ⊗ₘ g) ≫ μ[H]) := by
  unfold step
  rw [assoc,assoc,← whisker_exchange_assoc,← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc,associator_inv_naturality_left_assoc,← comp_whiskerRight,
    act_mul,ComonObj.comul_assoc]
  unfold act
  monoidal

theorem step_counit (H : C) [MonObj H] [ComonObj H] :
    step (ε[H] ≫ η[H]) = 𝟙 (H ⊗ H) := by
  unfold step act
  rw [whiskerLeft_comp,assoc,MonObj.mul_one,comp_whiskerRight,
    ← associator_inv_naturality_middle_assoc,← whiskerLeft_comp_assoc,ComonObj.counit_comul]
  monoidal

theorem step_iso (S : H ⟶ H)
    (l : Δ[H] ≫ S ▷ H ≫ μ[H] = ε[H] ≫ η[H])
    (r : Δ[H] ≫ H ◁ S ≫ μ[H] = ε[H] ≫ η[H]) :
    IsIso (step (𝟙 H)) :=
  ⟨step S,by rw [step_mul,id_tensorHom,r,step_counit],
    by rw [step_mul,tensorHom_id,l,step_counit]⟩

end CatLib.CentralHopf
