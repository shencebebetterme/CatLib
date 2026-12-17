/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.Pairings

/-! # Coherence of the double-dual tensor comparisons -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace Pairings
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

def swap {X : C} (P : Pairings X) : Pairings P.dual := ⟨X, P.backward, P.forward⟩

private theorem mate_from_cap {X Y : C} (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y) (g : Q.dual ⟶ P.dual)
    (h : g ▷ X ≫ P.forward.evaluation' = Q.dual ◁ f ≫ Q.forward.evaluation') :
    @rightAdjointMate C _ _ X Y P.right Q.right f = g := by
  let E := @tensorRightHomEquiv C _ _ Q.dual X P.dual (𝟙_ C) P.forward
  apply (cancel_mono (λ_ P.dual).inv).mp
  exact (@tensorRightHomEquiv_whiskerLeft_comp_evaluation C _ _ X Y P.right Q.right f).symm.trans
    ((congrArg E h.symm).trans (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X Q.dual P.right g))

private theorem tensor_cap {X Y : C} (P : Pairings X) (Q : Pairings Y) :
    (P.tensor Q).forward.evaluation' =
      𝟙 ((Q.dual ⊗ P.dual) ⊗ X ⊗ Y) ⊗≫ Q.dual ◁ (P.forward.evaluation' ▷ Y) ⊗≫
        Q.forward.evaluation' := rfl

private theorem unit_cap : (unit (C := C)).forward.evaluation' = (ρ_ (𝟙_ C)).hom := rfl

private theorem mate_assoc {X Y Z : C} (P : Pairings X) (Q : Pairings Y) (R : Pairings Z) :
    @rightAdjointMate C _ _ ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z)) ((P.tensor Q).tensor R).right
      (P.tensor (Q.tensor R)).right (α_ X Y Z).hom = (α_ R.dual Q.dual P.dual).hom := by
  apply mate_from_cap ((P.tensor Q).tensor R) (P.tensor (Q.tensor R))
  simp only [tensor_cap]
  dsimp only [tensor]
  monoidal

private theorem mate_left {X : C} (P : Pairings X) :
    @rightAdjointMate C _ _ (𝟙_ C ⊗ X) X ((unit (C := C)).tensor P).right P.right (λ_ X).hom =
      (ρ_ P.dual).inv := by
  apply mate_from_cap (unit.tensor P) P
  simp only [tensor_cap, unit_cap]
  dsimp only [unit, tensor]
  monoidal

private theorem mate_right {X : C} (P : Pairings X) :
    @rightAdjointMate C _ _ (X ⊗ 𝟙_ C) X (P.tensor (unit (C := C))).right P.right (ρ_ X).hom =
      (λ_ P.dual).inv := by
  apply mate_from_cap (P.tensor unit) P
  simp only [tensor_cap, unit_cap]
  dsimp only [unit, tensor]
  monoidal

private theorem mate_inverse {X Y : C} (P : Pairings X) (Q : Pairings Y)
    (e : X ≅ Y) (q : Q.dual ≅ P.dual)
    (h : @rightAdjointMate C _ _ X Y P.right Q.right e.hom = q.hom) :
    @rightAdjointMate C _ _ Y X Q.right P.right e.inv = q.inv := by
  apply (cancel_mono q.hom).mp
  rw [Iso.inv_hom_id, ← h, ← @comp_rightAdjointMate C _ _ X Y X P.right Q.right P.right,
    Iso.hom_inv_id, @rightAdjointMate_id C _ _ X P.right]

variable [RightRigidCategory C]

theorem lift_associator {X Y Z : C} (x : X ≅ (doubleDual C).obj X)
    (y : Y ≅ (doubleDual C).obj Y) (z : Z ≅ (doubleDual C).obj Z) :
    let t {A B : C} (a : A ≅ (doubleDual C).obj A) (b : B ≅ (doubleDual C).obj B) :=
      (a ⊗ᵢ b) ≪≫ doubleDualTensor A B
    (α_ X Y Z).hom ≫ (t x (t y z)).hom =
      (t (t x y) z).hom ≫ (doubleDual C).map (α_ X Y Z).hom := by
  intro t
  let P := ofLift x
  let Q := ofLift y
  let R := ofLift z
  have h := liftIso_natural ((P.tensor Q).tensor R) (P.tensor (Q.tensor R)) (α_ X Y Z).hom
    (α_ R.dual Q.dual P.dual).hom (mate_assoc P Q R) (mate_assoc R.swap Q.swap P.swap)
  simpa only [liftIso_tensor, P, Q, R, liftIso_ofLift, t] using h

attribute [local instance 2000] RightRigidCategory.rightDual

private theorem unit_liftIso : (unit (C := C)).liftIso = doubleDualUnit := by
  apply Iso.ext
  rfl

theorem lift_left_unitor {X : C} (x : X ≅ (doubleDual C).obj X) :
    (λ_ X).hom ≫ x.hom = (((doubleDualUnit (C := C)) ⊗ᵢ x) ≪≫ doubleDualTensor (𝟙_ C) X).hom ≫
      (doubleDual C).map (λ_ X).hom := by
  let P := ofLift x
  have h := liftIso_natural (unit.tensor P) P (λ_ X).hom (ρ_ P.dual).inv (mate_left P)
    (mate_inverse (P.swap.tensor unit) P.swap (ρ_ P.dual) (λ_ X).symm (mate_right P.swap))
  simpa only [liftIso_tensor, unit_liftIso, P, liftIso_ofLift] using h

theorem lift_right_unitor {X : C} (x : X ≅ (doubleDual C).obj X) :
    (ρ_ X).hom ≫ x.hom = ((x ⊗ᵢ (doubleDualUnit (C := C))) ≪≫ doubleDualTensor X (𝟙_ C)).hom ≫
      (doubleDual C).map (ρ_ X).hom := by
  let P := ofLift x
  have h := liftIso_natural (P.tensor unit) P (ρ_ X).hom (λ_ P.dual).inv (mate_right P)
    (mate_inverse (unit.tensor P.swap) P.swap (λ_ P.dual) (ρ_ X).symm (mate_left P.swap))
  simpa only [liftIso_tensor, unit_liftIso, P, liftIso_ofLift] using h
end Pairings

end CatLib.FusionCenter
