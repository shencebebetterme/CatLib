/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:53:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.OppositeAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The right fusion criterion for a lax central bialgebra -/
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

def right (X Y : C) : H ⊗ ((H ⊗ X) ⊗ Y) ⟶ (H ⊗ X) ⊗ H ⊗ Y :=
  r.split (H ⊗ X) Y ≫ ((α_ H H X).inv ≫ μ[H] ▷ X) ▷ (H ⊗ Y)

theorem right_factor (X Y : C) :
    r.right X Y = (α_ H (H ⊗ X) Y).inv ≫ (α_ H H X).inv ▷ Y ≫
      r.opFusion ▷ X ▷ Y ≫ (α_ H H X).hom ▷ Y ≫ (H ◁ r.s X) ▷ Y ≫
      (α_ H X H).inv ▷ Y ≫ (α_ _ _ _).hom := by
  unfold right LaxCentralCoalgebra.split CentralHopf.cross opFusion
  rw [r.tensor]
  calc
    _ = 𝟙 _ ⊗≫ Δ[H] ▷ ((H ⊗ X) ⊗ Y) ⊗≫ H ◁ r.s H ▷ (X ⊗ Y) ⊗≫
        ((H ⊗ H) ◁ r.s X ≫ μ[H] ▷ (X ⊗ H)) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem right_unit :
    r.opFusion = H ◁ (ρ_ H).inv ≫ H ◁ (ρ_ (H ⊗ 𝟙_ C)).inv ≫ r.right (𝟙_ C) (𝟙_ C) ≫
      ((ρ_ H).hom ⊗ₘ (ρ_ H).hom) := by
  rw [r.right_factor,r.unit]
  monoidal

theorem crossing_of_pre :
    letI := r.bimonad
    RightPreHopf (leftActionMonad C H) → ∀ X, IsIso (r.s X) := by
  let := r.bimonad
  intro h X
  have := r.augmentation.regular_right h X
  have t : IsIso (r.augmentation.v X).f :=
    (leftActionMonad C H).forget.map_isIso (r.augmentation.v X)
  rwa [r.v_f,isIso_comp_right_iff] at t

end LaxCentralBialgebra

namespace CentralBialg
variable (A : CentralBialg C)

def RightHopf : Prop :=
  ∃ i : ∀ X, IsIso (A.data.s X), letI := i; ∃ S : A.X ⟶ A.X,
    Δ[A.X] ≫ S ▷ A.X ≫ A.data.opposite = ε[A.X] ≫ η[A.X] ∧
    Δ[A.X] ≫ A.X ◁ S ≫ A.data.opposite = ε[A.X] ≫ η[A.X]

theorem right_criterion :
    (RightFusionInvertible A.realize.T ↔ RightPreHopf A.realize.T) ∧
    (RightPreHopf A.realize.T ↔ A.RightHopf) := by
  refine ⟨A.realize.a.right_pre_iff.symm,?_⟩
  constructor
  · intro h
    have i := A.data.crossing_of_pre h
    refine ⟨i,A.data.opFusion_iff.mp ?_⟩
    have : IsIso (A.data.right (𝟙_ C) (𝟙_ C)) := (rightPreHopf_iff.mp h) _
    rw [A.data.right_unit]
    infer_instance
  · rintro ⟨i,t⟩
    have := A.data.opFusion_iff.mpr t
    apply A.realize.a.right_pre_iff.mpr
    intro X Y
    change IsIso (A.data.right X Y)
    rw [A.data.right_factor]
    infer_instance

end CentralBialg
end CatLib.Bimonad
