/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:32:47 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Pairs
public import CatLib.TensorCategory.Center.Bimodule.Presentation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Presents is closed under the tensor unit and product
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

open MonObj

theorem unit_presents (A : C) [MonObj A] :
    Presents (𝟙_ (Center C)) (𝟙_ (Center (Modules A))) η[A] where
  free := by
    change IsIso (η[A] ▷ A ≫ μ[A])
    rw [MonObj.one_mul]
    infer_instance
  crossing N := by
    change front (𝟙_ (Modules A)) η[A] N ≫ (λ_ N).hom.hom ≫ (ρ_ N).inv.hom =
      ((λ_ N.X).hom ≫ (ρ_ N.X).inv) ≫ back (𝟙_ (Modules A)) η[A] N
    have : IsIso (ρ_ N).hom.hom :=
      (Bimod.forget (Mon.mk A) (B := Mon.mk A)).map_isIso (ρ_ N).hom
    apply (cancel_mono (ρ_ N).hom.hom).mp
    have e : (ρ_ N).inv.hom ≫ (ρ_ N).hom.hom = 𝟙 _ :=
      congrArg Bimod.Hom.hom (ρ_ N).inv_hom_id
    have u : η[A] ▷ N.X ≫ N.actLeft = (λ_ N.X).hom := N.one_actLeft
    have v : N.X ◁ η[A] ≫ N.actRight = (ρ_ N.X).hom := N.actRight_one
    simp only [front, back, assoc, e, comp_id, q_left, q_right, u, v, Iso.inv_hom_id]

namespace Presents
variable {Z W : Center C} {P Q : Center (Modules A)} {i : Z.1 ⟶ P.1.X} {j : W.1 ⟶ Q.1.X}
  (h : Presents Z P i) (k : Presents W Q j)

include h k

theorem tensor_crossing (N : Modules A) :
    front (P.1 ⊗ Q.1) (pair i j) N ≫ swap (P ⊗ Q) N =
      ((Z ⊗ W).2.β N.X).hom ≫ back (P.1 ⊗ Q.1) (pair i j) N := by
  change front (P.1 ⊗ Q.1) (pair i j) N ≫ (α_ P.1 Q.1 N).hom.hom ≫
    (P.1 ◁ (Q.2.β N).hom).hom ≫ (α_ P.1 N Q.1).inv.hom ≫
    ((P.2.β N).hom ▷ Q.1).hom ≫ (α_ N P.1 Q.1).hom.hom =
    ((α_ Z.1 W.1 N.X).hom ≫ Z.1 ◁ (W.2.β N.X).hom ≫ (α_ Z.1 N.X W.1).inv ≫
      (Z.2.β N.X).hom ▷ W.1 ≫ (α_ N.X Z.1 W.1).hom) ≫ _
  rw [front_pair_assoc, front_map_assoc, ← whiskerLeft_comp_assoc]
  erw [k.crossing, whiskerLeft_comp, assoc, pair_middle_assoc, back_map_assoc,
    ← comp_whiskerRight_assoc, h.crossing, comp_whiskerRight, assoc, back_pair]
  simp only [assoc]

/-- The balanced product of generators presents the tensor product
in the center. -/
theorem tensor : Presents (Z ⊗ W) (P ⊗ Q) (pair i j) where
  free := by
    let := h.free
    let := k.free
    change IsIso (rightLift (P.1 ⊗ Q.1) (pair i j))
    rw [rightLift_pair]
    infer_instance
  crossing := h.tensor_crossing k

end Presents

end CatLib.BimoduleCenter
