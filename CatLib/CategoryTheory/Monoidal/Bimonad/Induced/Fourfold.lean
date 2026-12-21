/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:08:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Oplax
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Detecting cocommutativity on the fourfold coproduct -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open CentralHopf
namespace LaxCentralCoalgebra
variable [ComonObj H] (r : LaxCentralCoalgebra H)

def four (H : C) [ComonObj H] : H ⟶ (H ⊗ H) ⊗ H ⊗ H :=
  Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H])

theorem four_middle :
    four H = 𝟙 _ ⊗≫ Δ[H] ⊗≫ Δ[H] ▷ H ⊗≫ (H ◁ Δ[H]) ▷ H ⊗≫ 𝟙 ((H ⊗ H) ⊗ H ⊗ H) := by
  rw [four,MonoidalCategory.tensorHom_def',← assoc,ComonObj.comul_assoc]
  calc
    _ = 𝟙 _ ⊗≫ Δ[H] ⊗≫ (Δ[H] ≫ Δ[H] ▷ H) ▷ H ⊗≫ 𝟙 ((H ⊗ H) ⊗ H ⊗ H) := by monoidal
    _ = _ := by
      rw [show Δ[H] ≫ Δ[H] ▷ H = Δ[H] ≫ H ◁ Δ[H] ≫ (α_ H H H).inv by
        rw [← assoc,ComonObj.comul_assoc,assoc,assoc,Iso.hom_inv_id,comp_id]]
      monoidal

theorem four_of_comm (h : Δ[H] ≫ r.s H = Δ[H]) :
    four H ≫ cross H (r.s H) H = four H := by
  rw [four_middle,cross]
  calc
    _ = 𝟙 _ ⊗≫ Δ[H] ⊗≫ Δ[H] ▷ H ⊗≫ (H ◁ (Δ[H] ≫ r.s H)) ▷ H ⊗≫ 𝟙 ((H ⊗ H) ⊗ H ⊗ H) := by monoidal
    _ = _ := by rw [h]

def removeOuter (H : C) [ComonObj H] : (H ⊗ H) ⊗ H ⊗ H ⟶ H ⊗ H :=
  ((ε[H] ▷ H) ⊗ₘ (H ◁ ε[H])) ≫ ((λ_ H).hom ⊗ₘ (ρ_ H).hom)

theorem remove_four : four H ≫ removeOuter H = Δ[H] := by
  rw [four,removeOuter,assoc,← assoc (Δ[H] ⊗ₘ _),tensorHom_comp_tensorHom,
    ComonObj.counit_comul,ComonObj.comul_counit,tensorHom_comp_tensorHom]
  simp

theorem remove_cross :
    cross H (r.s H) H ≫ removeOuter H = removeOuter H ≫ r.s H := by
  have t := cross_nat ε[H] (𝟙 H) (𝟙 H) ε[H] (a := r.s H) (b := r.s H) (by simp)
  simp only [tensorHom_id,id_tensorHom] at t
  rw [removeOuter,← assoc,← t,assoc,assoc]
  unfold cross
  monoidal

theorem four_iff : four H ≫ cross H (r.s H) H = four H ↔ Δ[H] ≫ r.s H = Δ[H] := by
  refine ⟨fun h => ?_,r.four_of_comm⟩
  rw [← remove_four,assoc,← r.remove_cross,← assoc,h]

end LaxCentralCoalgebra
end CatLib.Bimonad
