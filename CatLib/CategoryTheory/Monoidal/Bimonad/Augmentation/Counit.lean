/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:11:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.TensorBimonad
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The counit as a regular augmentation -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

def scalar (H : C) [ComonObj H] (X : C) : H ⊗ X ⟶ X := ε[H] ▷ X ≫ (λ_ X).hom

namespace LaxCentralCoalgebra
variable [ComonObj H] (r : LaxCentralCoalgebra H)

theorem split_right (X Y : C) :
    r.split X Y ≫ (H ⊗ X) ◁ scalar H Y = (α_ H X Y).inv := by
  have w := cross_left Y (𝟙 H) ε[H] (a := r.s X) (b := (λ_ X).hom ≫ (ρ_ X).inv)
    (r.counit X).symm
  simp only [id_tensorHom,id_whiskerRight] at w
  rw [split,scalar,whiskerLeft_comp,assoc,← assoc (cross _ _ _),← w,assoc,
    ← comp_whiskerRight_assoc,ComonObj.comul_counit,cross]
  monoidal

theorem split_left (X Y : C) :
    r.split X Y ≫ scalar H X ▷ (H ⊗ Y) =
      (α_ H X Y).inv ≫ r.s X ▷ Y ≫ (α_ X H Y).hom := by
  have w := cross_left Y ε[H] (𝟙 H) (a := r.s X) (b := r.s X) (by simp)
  simp only [tensorHom_id,id_whiskerRight] at w
  rw [split,scalar,comp_whiskerRight,assoc,← assoc (cross _ _ _),← w,assoc,
    ← comp_whiskerRight_assoc,ComonObj.counit_comul,cross]
  monoidal

theorem scalar_tensor (X Y : C) : r.split X Y ≫ (scalar H X ⊗ₘ scalar H Y) =
    scalar H (X ⊗ Y) := by
  rw [MonoidalCategory.tensorHom_def',← assoc,r.split_right]
  unfold scalar
  monoidal

end LaxCentralCoalgebra

namespace LaxCentralBialgebra
variable [MonObj H] [ComonObj H] (r : LaxCentralBialgebra H)

def augmentation :
    letI := r.bimonad
    Augmentation (leftActionMonad C H) := by
  let := r.bimonad
  exact {
    e := {
      app X := scalar H X
      naturality := fun {X Y} f => by
        change H ◁ f ≫ scalar H Y = scalar H X ≫ f
        rw [scalar,scalar,whisker_exchange_assoc,leftUnitor_naturality,assoc] }
    unit X := by
      change ((λ_ X).inv ≫ η[H] ▷ X) ≫ scalar H X = _
      rw [scalar,assoc,← comp_whiskerRight_assoc,r.one_counit,id_whiskerRight,id_comp,Iso.inv_hom_id]
    mul X := by
      change ((α_ H H X).inv ≫ μ[H] ▷ X) ≫ scalar H X = H ◁ scalar H X ≫ scalar H X
      rw [scalar,assoc,← comp_whiskerRight_assoc,r.mul_counit,MonoidalCategory.tensorHom_def']
      monoidal
    tensor := r.scalar_tensor
    one := rfl }

theorem u_f (X : C) : letI := r.bimonad
    (r.augmentation.u X).f = (ρ_ H).inv ▷ X := by
  change H ◁ (λ_ X).inv ≫ r.split (𝟙_ C) X ≫ (H ⊗ 𝟙_ C) ◁ scalar H X = _
  rw [r.split_right]
  monoidal

theorem v_f (X : C) : letI := r.bimonad
    (r.augmentation.v X).f = r.s X ≫ X ◁ (ρ_ H).inv := by
  change H ◁ (ρ_ X).inv ≫ r.split X (𝟙_ C) ≫ scalar H X ▷ (H ⊗ 𝟙_ C) = _
  rw [r.split_left]
  monoidal

def regular :
    letI := r.bimonad
    Regular (leftActionMonad C H) := by
  let := r.bimonad
  refine ⟨r.augmentation,fun X => ?_⟩
  have : IsIso (r.augmentation.u X).f := by
    rw [r.u_f]
    infer_instance
  exact (leftActionMonad C H).algebra_iso_of_iso _

end LaxCentralBialgebra
end CatLib.Bimonad
