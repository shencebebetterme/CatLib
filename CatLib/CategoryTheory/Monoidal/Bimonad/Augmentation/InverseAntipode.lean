/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:55:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.CenterObject
import Mathlib.CategoryTheory.Monoidal.Conv

/-! # The opantipode is the inverse of the antipode

The left opantipode equation suffices in the presence of an antipode.
Compose it on either side with S and use uniqueness of convolution inverses.
-/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace LaxCentralBialgebra.Antipode
variable [MonObj H] [ComonObj H] {r : LaxCentralBialgebra H} [∀ X, IsIso (r.s X)]
variable {S : H ⟶ H} (h : r.Antipode S)
include h

omit [∀ X, IsIso (r.s X)] in
theorem slide : (S ⊗ₘ S) ≫ r.s H = r.s H ≫ (S ⊗ₘ S) := by
  rw [MonoidalCategory.tensorHom_def,assoc,r.natural,← assoc,h.central H,
    assoc,whisker_exchange]

theorem opposite_mul : r.opposite ≫ S = (S ⊗ₘ S) ≫ μ[H] := by
  rw [opposite,assoc,h.mul,← assoc (S ⊗ₘ S),h.slide,assoc,IsIso.inv_hom_id_assoc]

theorem inverse {P : H ⟶ H} (p : Δ[H] ≫ P ▷ H ≫ r.opposite = ε[H] ≫ η[H]) :
    P ≫ S = 𝟙 H ∧ S ≫ P = 𝟙 H := by
  constructor
  · apply left_inv_eq_right_inv (M := Conv H H) (a := S)
    · rw [Conv.mul_eq,Conv.one_eq,comp_whiskerRight,assoc,
        ← assoc (S ▷ H),← MonoidalCategory.tensorHom_def,← h.opposite_mul,
        ← assoc (P ▷ H),← assoc,p,assoc,h.unit]
    · rw [Conv.mul_eq,Conv.one_eq,whiskerLeft_id,id_comp,h.left]
  · symm
    apply left_inv_eq_right_inv (M := Conv H H) (a := S)
    · rw [Conv.mul_eq,Conv.one_eq,id_whiskerRight,id_comp,h.right]
    · have t := congrArg (S ≫ ·) p
      rw [← assoc S ε[H],h.counit,← assoc,h.comul,← h.slide,assoc,assoc,
        ← assoc (r.s H),← r.natural P,opposite,assoc,IsIso.hom_inv_id_assoc,
        MonoidalCategory.tensorHom_def,assoc,← whiskerLeft_comp_assoc] at t
      exact t

theorem inverse_opposite [IsIso S] :
    Δ[H] ≫ inv S ▷ H ≫ r.opposite = ε[H] ≫ η[H] ∧
    Δ[H] ≫ H ◁ inv S ≫ r.opposite = ε[H] ≫ η[H] := by
  constructor
  · rw [← cancel_mono S,assoc,assoc,h.opposite_mul,MonoidalCategory.tensorHom_def,assoc,
      ← comp_whiskerRight_assoc,IsIso.inv_hom_id,id_whiskerRight,id_comp,h.right,assoc,h.unit]
  · rw [← cancel_mono S,assoc,assoc,h.opposite_mul,MonoidalCategory.tensorHom_def',assoc,
      ← whiskerLeft_comp_assoc,IsIso.inv_hom_id,whiskerLeft_id,id_comp,h.left,assoc,h.unit]

end LaxCentralBialgebra.Antipode
end CatLib.Bimonad
