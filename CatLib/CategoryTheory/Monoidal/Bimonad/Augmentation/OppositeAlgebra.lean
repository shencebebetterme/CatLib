/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:52:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Restriction

/-! # Opposite multiplication in reversed tensor order -/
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
variable [IsIso (r.s H)]

def opposite : H ⊗ H ⟶ H := inv (r.s H) ≫ μ[H]

theorem opposite_one : H ◁ η[H] ≫ r.opposite = (ρ_ H).hom := by
  have e := r.one H
  unfold opposite
  rw [show H ◁ η[H] = (ρ_ H).hom ≫ (λ_ H).inv ≫ η[H] ▷ H ≫ r.s H by rw [e]; simp]
  simp

theorem one_opposite : η[H] ▷ H ≫ r.opposite = (λ_ H).hom := by
  have e := r.natural η[H]
  unfold opposite
  rw [show η[H] ▷ H = (λ_ H).hom ≫ (ρ_ H).inv ≫ H ◁ η[H] ≫ r.s H by
    rw [e,r.unit]; simp]
  simp

theorem opposite_assoc : H ◁ r.opposite ≫ r.opposite =
    (α_ H H H).inv ≫ r.opposite ▷ H ≫ r.opposite := by
  have : IsIso (r.s (H ⊗ H)) := by rw [r.tensor]; infer_instance
  apply (cancel_epi ((r.s (H ⊗ H) ≫ r.s H ▷ H) ≫ (α_ H H H).hom)).mp
  unfold opposite
  conv_rhs =>
    rw [assoc, Iso.hom_inv_id_assoc,assoc,← comp_whiskerRight_assoc,
      IsIso.hom_inv_id_assoc,← assoc,← r.natural μ[H],assoc,IsIso.hom_inv_id_assoc]
  rw [← r.natural (r.s H),r.tensor,assoc,assoc,assoc,assoc,assoc,assoc,
    Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,IsIso.hom_inv_id_assoc,
    ← cancel_epi (α_ H H H).hom]
  have m := congrArg (· ≫ inv (r.s H) ≫ μ[H]) (r.mul H)
  simp only [assoc,IsIso.hom_inv_id_assoc] at m
  rw [← m,MonObj.mul_assoc]

@[instance_reducible] def reversedMon : @MonObj C _ (tensorReversal C) H :=
  @MonObj.mk C _ (tensorReversal C) H η[H] r.opposite r.opposite_one r.one_opposite r.opposite_assoc

@[instance_reducible] def reversedComon : @ComonObj C _ (tensorReversal C) H :=
  @ComonObj.mk C _ (tensorReversal C) H ε[H] Δ[H] (ComonObj.comul_counit H)
    (ComonObj.counit_comul H) (by
      change Δ[H] ≫ Δ[H] ▷ H = Δ[H] ≫ H ◁ Δ[H] ≫ (α_ H H H).inv
      rw [← assoc,ComonObj.comul_assoc,assoc,assoc,Iso.hom_inv_id,comp_id])

def opFusion : H ⊗ H ⟶ H ⊗ H :=
  Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ r.s H ≫ (α_ H H H).inv ≫ μ[H] ▷ H

theorem opFusion_factor :
    r.opFusion = r.s H ≫ H ◁ Δ[H] ≫ (α_ H H H).inv ≫ r.opposite ▷ H := by
  rw [← assoc,r.comul,opFusion,opposite]
  simp only [assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight,IsIso.hom_inv_id_assoc]

/-- Lemma 5.1(b). Only the self-crossing needs to be invertible. -/
theorem opFusion_iff :
    IsIso r.opFusion ↔ ∃ S : H ⟶ H,
      Δ[H] ≫ S ▷ H ≫ r.opposite = ε[H] ≫ η[H] ∧
      Δ[H] ≫ H ◁ S ≫ r.opposite = ε[H] ≫ η[H] := by
  rw [r.opFusion_factor,isIso_comp_left_iff]
  exact (@Galois.fusion_iff C _ (tensorReversal C) H r.reversedMon (reversedComon (H := H))).trans
    (exists_congr fun _ => and_comm)

end LaxCentralBialgebra
end CatLib.Bimonad
