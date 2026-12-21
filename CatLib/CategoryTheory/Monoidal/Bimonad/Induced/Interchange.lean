/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:08:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Fourfold
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Comonoidality of comultiplication and the middle crossing -/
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

def distribute (X Y : C) :
    ((H ⊗ H) ⊗ H ⊗ H) ⊗ (X ⊗ Y) ⟶ ((H ⊗ H) ⊗ X) ⊗ (H ⊗ H) ⊗ Y :=
  cross (H ⊗ H) (doubleCross (r.s X)) Y

theorem separate (X Y : C) :
    r.split X Y ≫ (Δ[H] ▷ X ⊗ₘ Δ[H] ▷ Y) =
      four H ▷ (X ⊗ Y) ≫ r.distribute X Y := by
  have h : Δ[H] ▷ X ≫ doubleCross (r.s X) = r.s X ≫ X ◁ Δ[H] := by
    simp only [doubleCross,r.comul]
  rw [four,comp_whiskerRight,assoc,distribute,cross_left Y Δ[H] Δ[H] h,split,assoc]

theorem together (X Y : C) :
    (Δ[H] ▷ (X ⊗ Y) ≫ (α_ H H (X ⊗ Y)).hom) ≫ H ◁ r.split X Y ≫
      r.split (H ⊗ X) (H ⊗ Y) ≫ ((α_ H H X).inv ⊗ₘ (α_ H H Y).inv) =
      (four H ≫ cross H (r.s H) H) ▷ (X ⊗ Y) ≫ r.distribute X Y := by
  unfold split distribute four
  rw [assoc,assoc,whisker_exchange_assoc,whiskerLeft_comp,assoc,
    r.columns,MonoidalCategory.tensorHom_def Δ[H]]
  monoidal

theorem distribute_iso : IsIso (r.distribute (𝟙_ C) (𝟙_ C)) := by
  rw [distribute,doubleCross,r.unit,cross]
  infer_instance

def ComonoidalDelta : Prop := ∀ X Y,
    (Δ[H] ▷ (X ⊗ Y) ≫ (α_ H H (X ⊗ Y)).hom) ≫ H ◁ r.split X Y ≫
      r.split (H ⊗ X) (H ⊗ Y) = r.split X Y ≫
        ((Δ[H] ▷ X ≫ (α_ H H X).hom) ⊗ₘ (Δ[H] ▷ Y ≫ (α_ H H Y).hom))

theorem delta_iff : r.ComonoidalDelta ↔ Δ[H] ≫ r.s H = Δ[H] := by
  have test (X Y : C) :
      ((Δ[H] ▷ (X ⊗ Y) ≫ (α_ H H (X ⊗ Y)).hom) ≫ H ◁ r.split X Y ≫
        r.split (H ⊗ X) (H ⊗ Y) = r.split X Y ≫
          ((Δ[H] ▷ X ≫ (α_ H H X).hom) ⊗ₘ (Δ[H] ▷ Y ≫ (α_ H H Y).hom))) ↔
      (four H ≫ cross H (r.s H) H) ▷ (X ⊗ Y) ≫ r.distribute X Y =
        four H ▷ (X ⊗ Y) ≫ r.distribute X Y := by
    rw [← cancel_mono ((α_ H H X).inv ⊗ₘ (α_ H H Y).inv),assoc,assoc (H ◁ r.split X Y),r.together,
      assoc,tensorHom_comp_tensorHom,assoc,assoc,Iso.hom_inv_id,Iso.hom_inv_id,
      comp_id,comp_id,r.separate]
  rw [← r.four_iff]
  constructor
  · intro h
    have := r.distribute_iso
    have p := (test _ _).mp (h (𝟙_ C) (𝟙_ C))
    rw [cancel_mono] at p
    apply (whiskerRight_iff _ _).mp
    apply (whiskerRight_iff _ _).mp
    rw [whiskerRight_tensor_symm,whiskerRight_tensor_symm,p]
  · intro h X Y
    exact (test X Y).mpr (by rw [h])

end LaxCentralCoalgebra
end CatLib.Bimonad
