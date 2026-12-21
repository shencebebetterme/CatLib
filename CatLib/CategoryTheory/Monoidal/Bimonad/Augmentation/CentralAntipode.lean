/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:46:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.LeftFusion
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The antipode in the lax center -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace LaxCentralBialgebra
open Galois
variable [MonObj H] [ComonObj H] (r : LaxCentralBialgebra H)

theorem insert_cross (X : C) :
    Galois.insert H ▷ X ≫ doubleCross (r.s X) = r.s X ≫ X ◁ Galois.insert H := by
  unfold Galois.insert doubleCross
  calc
    _ = 𝟙 _ ⊗≫ H ◁ (η[H] ▷ X ≫ r.s X) ⊗≫ r.s X ▷ H ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((H ⊗ X) ◁ η[H] ≫ r.s X ▷ H) ⊗≫ 𝟙 _ := by rw [r.one]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem read_cross (X : C) :
    Galois.read H ▷ X ≫ r.s X = doubleCross (r.s X) ≫ X ◁ Galois.read H := by
  unfold Galois.read doubleCross
  symm
  calc
    _ = 𝟙 _ ⊗≫ H ◁ r.s X ⊗≫ (r.s X ≫ X ◁ ε[H]) ▷ H ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (H ◁ r.s X ≫ ε[H] ▷ (X ⊗ H)) ⊗≫ 𝟙 _ := by rw [r.counit]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem fusion_cross (X : C) :
    fusion H ▷ X ≫ doubleCross (r.s X) = doubleCross (r.s X) ≫ X ◁ fusion H := by
  unfold fusion doubleCross
  calc
    _ = 𝟙 _ ⊗≫ Δ[H] ▷ (H ⊗ X) ⊗≫ H ◁ (μ[H] ▷ X ≫ r.s X) ⊗≫ r.s X ▷ H ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Δ[H] ▷ (H ⊗ X) ≫ (H ⊗ H) ◁ r.s X) ⊗≫
        H ◁ r.s X ▷ H ⊗≫ r.s X ▷ H ▷ H ⊗≫ X ◁ H ◁ μ[H] ⊗≫ 𝟙 _ := by
      rw [r.mul]
      calc
        _ = 𝟙 _ ⊗≫ Δ[H] ▷ (H ⊗ X) ⊗≫ (H ⊗ H) ◁ r.s X ⊗≫ H ◁ r.s X ▷ H ⊗≫
          ((H ⊗ X) ◁ μ[H] ≫ r.s X ▷ H) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ H ◁ r.s X ⊗≫ (r.s X ≫ X ◁ Δ[H]) ▷ H ⊗≫ X ◁ H ◁ μ[H] ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange,r.comul]
      monoidal
    _ = _ := by monoidal

theorem antipode_cross [IsIso (fusion H)] (X : C) :
    antipode H ▷ X ≫ r.s X = r.s X ≫ X ◁ antipode H := by
  have h : inv (fusion H) ▷ X ≫ doubleCross (r.s X) = doubleCross (r.s X) ≫ X ◁ inv (fusion H) := by
    apply (cancel_epi (fusion H ▷ X)).mp
    rw [← comp_whiskerRight_assoc,IsIso.hom_inv_id,id_whiskerRight,id_comp,
      ← assoc,r.fusion_cross,assoc,← whiskerLeft_comp,IsIso.hom_inv_id,whiskerLeft_id,comp_id]
  unfold antipode solution
  rw [comp_whiskerRight,comp_whiskerRight,assoc,r.read_cross,assoc,← assoc _ (doubleCross _),
    h,← assoc,← assoc (Galois.insert H ▷ X),r.insert_cross]
  simp only [whiskerLeft_comp,assoc]

end LaxCentralBialgebra
namespace CentralBialg

/-- An antipode in the lax center. Its underlying morphism must commute
with every component of the half-braiding. -/
def LeftHopf (A : CentralBialg C) : Prop :=
  ∃ S : A.X ⟶ A.X, (∀ X, S ▷ X ≫ A.data.s X = A.data.s X ≫ X ◁ S) ∧
    Δ[A.X] ≫ S ▷ A.X ≫ μ[A.X] = ε[A.X] ≫ η[A.X] ∧
    Δ[A.X] ≫ A.X ◁ S ≫ μ[A.X] = ε[A.X] ≫ η[A.X]

theorem leftHopf_iff (A : CentralBialg C) :
    A.LeftHopf ↔ IsIso (Galois.fusion A.X) := by
  constructor
  · rintro ⟨S,_,l,r⟩
    exact Galois.fusion_iff.mpr ⟨S,l,r⟩
  · intro h
    exact ⟨_,A.data.antipode_cross,Galois.left,Galois.right⟩

/-- Proposition 5.4(a). -/
theorem left_criterion (A : CentralBialg C) :
    (LeftFusionInvertible A.realize.T ↔ LeftPreHopf A.realize.T) ∧
    (LeftPreHopf A.realize.T ↔ A.LeftHopf) := by
  have h : LeftPreHopf A.realize.T → A.LeftHopf := fun t =>
    A.leftHopf_iff.mpr (A.data.iso_of_pre t)
  have g : A.LeftHopf → LeftFusionInvertible A.realize.T := by
    rintro ⟨S,_,l,r⟩
    exact A.data.fusion_of_antipode S l r
  exact ⟨⟨fun t => t _,g ∘ h⟩,⟨h,fun t => g t _⟩⟩

end CentralBialg
end CatLib.Bimonad
