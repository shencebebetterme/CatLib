/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:45:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.CrossedCoaction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Equivalence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Left fusion and the Galois map, without invertibility of the crossing -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace LaxCentralBialgebra
variable [MonObj H] [ComonObj H] (r : LaxCentralBialgebra H)

def left (X Y : C) : H ⊗ X ⊗ H ⊗ Y ⟶ (H ⊗ X) ⊗ H ⊗ Y :=
  r.split X (H ⊗ Y) ≫ (H ⊗ X) ◁ ((α_ H H Y).inv ≫ μ[H] ▷ Y)

theorem left_factor (X Y : C) :
    r.left X Y = (α_ H X (H ⊗ Y)).inv ≫ (α_ (H ⊗ X) H Y).inv ≫
      Galois.op (r.coaction X) (Galois.regular H) (𝟙 H) ▷ Y ≫ (α_ _ _ _).hom := by
  rw [left,r.split_coact]
  simp only [Galois.op,Galois.act,Galois.regular,id_whiskerRight,id_comp]
  monoidal

theorem left_unit :
    Galois.fusion H = H ◁ (ρ_ H).inv ≫ H ◁ (λ_ (H ⊗ 𝟙_ C)).inv ≫ r.left (𝟙_ C) (𝟙_ C) ≫
      ((ρ_ H).hom ⊗ₘ (ρ_ H).hom) := by
  unfold left LaxCentralCoalgebra.split CentralHopf.cross Galois.fusion
  rw [r.unit]
  monoidal

theorem fusion_of_antipode (S : H ⟶ H)
    (l : Δ[H] ≫ S ▷ H ≫ μ[H] = ε[H] ≫ η[H])
    (q : Δ[H] ≫ H ◁ S ≫ μ[H] = ε[H] ≫ η[H]) :
    letI := r.bimonad
    LeftFusionInvertible (leftActionMonad C H) := by
  intro X Y
  have := Galois.op_iso (r.coaction X) (Galois.regular H) S l q
  change IsIso (r.left X Y)
  rw [r.left_factor]
  infer_instance

theorem iso_of_pre :
    letI := r.bimonad
    LeftPreHopf (leftActionMonad C H) → IsIso (Galois.fusion H) := by
  intro h
  have : IsIso (r.left (𝟙_ C) (𝟙_ C)) := h (𝟙_ C)
  rw [r.left_unit]
  infer_instance

end LaxCentralBialgebra
end CatLib.Bimonad
