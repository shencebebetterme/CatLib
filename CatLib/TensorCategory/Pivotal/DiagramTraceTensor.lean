module

public import CatLib.TensorCategory.Pivotal.DiagramTrace

/-!
# Iterated partial traces and changes of exterior region

The tensor of two exact pairings gives a nested closure. We first prove
this for any chosen pair of dualities, then use the pivot to identify it
with the chosen closure on `X ⊗ Y`. For spherical traces, changing from
one exposed strand to the other preserves the closed evaluation.

See Barrett–Westbury, *Spherical categories*, §§1–2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {A B X Y : C}

namespace FusionCenter.Pairings

/-- A pair of dualities on `X` closes the right strand of `A ⊗ X ⟶ B ⊗ X`. -/
def closeRight (P : Pairings X) (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  closeRightWith P.forward.coevaluation' P.backward.evaluation' f

/-- The opposite choice of bends closes `X` in `X ⊗ A ⟶ X ⊗ B`. -/
def closeLeft (P : Pairings X) (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  closeLeftWith P.backward.coevaluation' P.forward.evaluation' f

/-- On the right, the innermost closure of `X ⊗ Y` is the `Y`-closure. -/
theorem closeRight_tensor (P : Pairings X) (Q : Pairings Y)
    (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    (P.tensor Q).closeRight f =
      P.closeRight (Q.closeRight ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv)) := by
  change closeRightWith
    (P.forward.coevaluation' ⊗≫ (X ◁ Q.forward.coevaluation') ▷ P.dual ⊗≫
      𝟙 ((X ⊗ Y) ⊗ (Q.dual ⊗ P.dual)))
    (𝟙 ((X ⊗ Y) ⊗ (Q.dual ⊗ P.dual)) ⊗≫ X ◁ (Q.backward.evaluation' ▷ P.dual) ⊗≫
      P.backward.evaluation') f = _
  dsimp only [closeRight, closeRightWith]
  monoidal

/-- On the left, the innermost closure of `X ⊗ Y` is the `X`-closure. -/
theorem closeLeft_tensor (P : Pairings X) (Q : Pairings Y)
    (f : (X ⊗ Y) ⊗ A ⟶ (X ⊗ Y) ⊗ B) :
    (P.tensor Q).closeLeft f =
      Q.closeLeft (P.closeLeft ((α_ X Y A).inv ≫ f ≫ (α_ X Y B).hom)) := by
  change closeLeftWith
    (Q.backward.coevaluation' ⊗≫ (Q.dual ◁ P.backward.coevaluation') ▷ Y ⊗≫
      𝟙 ((Q.dual ⊗ P.dual) ⊗ (X ⊗ Y)))
    (𝟙 ((Q.dual ⊗ P.dual) ⊗ (X ⊗ Y)) ⊗≫ Q.dual ◁ (P.forward.evaluation' ▷ Y) ⊗≫
      Q.forward.evaluation') f = _
  dsimp only [closeLeft, closeLeftWith]
  monoidal

variable [RightRigidCategory C] (P : Pairings X)

/-- Transport the cap of `P` to the chosen dual via `P.firstIso`. -/
theorem bidualCap_liftIso :
    bidualCap P.liftIso = X ◁ P.firstIso.hom ≫ P.backward.evaluation' := by
  change (P.secondIso.hom ≫ P.firstIso.homᘁ) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ) = _
  have h : P.secondIso.hom ▷ P.dual ≫ ε_ P.dual (P.dualᘁ) = P.backward.evaluation' :=
    rightDualIso_evaluation P.backward (RightRigidCategory.rightDual P.dual).exact
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, h]

/-- Transport the cup of `P` to the chosen dual via `P.firstIso`. -/
theorem bidualCup_liftIso :
    bidualCup P.liftIso ≫ P.firstIso.hom ▷ X = P.backward.coevaluation' := by
  have h : P.backward.coevaluation' ≫ P.dual ◁ P.secondIso.hom = η_ P.dual (P.dualᘁ) :=
    rightDualIso_coevaluation P.backward (RightRigidCategory.rightDual P.dual).exact
  change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ (Xᘁ : C) ◁ (P.firstIso.invᘁ ≫ P.secondIso.inv)) ≫ _ = _
  rw [whiskerLeft_comp, ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    whisker_exchange, Category.assoc, ← Category.assoc (P.firstIso.inv ▷ _),
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, ← h, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
    Category.comp_id]

/-- Changing the dual to `Xᘁ` while retaining the induced lift preserves a right closure. -/
theorem closeRight_liftIso (f : A ⊗ X ⟶ B ⊗ X) :
    closeRightWith (η_ X (Xᘁ)) (bidualCap P.liftIso) f = P.closeRight f := by
  have h : η_ X (Xᘁ) ≫ X ◁ P.firstIso.hom = P.forward.coevaluation' :=
    rightDualIso_coevaluation (RightRigidCategory.rightDual X).exact P.forward
  rw [bidualCap_liftIso, ← closeRightWith_slide, h]
  rfl

/-- Changing the dual to `Xᘁ` while retaining the induced lift preserves a left closure. -/
theorem closeLeft_liftIso (f : X ⊗ A ⟶ X ⊗ B) :
    closeLeftWith (bidualCup P.liftIso) (ε_ X (Xᘁ)) f = P.closeLeft f := by
  have h : P.firstIso.hom ▷ X ≫ P.forward.evaluation' = ε_ X (Xᘁ) :=
    rightDualIso_evaluation (RightRigidCategory.rightDual X).exact P.forward
  rw [← h, ← closeLeftWith_slide, bidualCup_liftIso]
  rfl

end FusionCenter.Pairings

namespace PivotalStructure
variable [RightRigidCategory C] (p : PivotalStructure C)

private theorem tensor_lift (X Y : C) :
    ((Pairings.ofLift (X := X) (p.iso.app X)).tensor
      (Pairings.ofLift (X := Y) (p.iso.app Y))).liftIso = p.iso.app (X ⊗ Y) := by
  rw [Pairings.liftIso_tensor, Pairings.liftIso_ofLift, Pairings.liftIso_ofLift]
  exact Iso.ext (p.tensor X Y).symm

/-- Closing `X ⊗ Y` on the right amounts to closing `Y` and then `X`. -/
theorem closeRight_tensor (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    p.closeRight f =
      p.closeRight (p.closeRight ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv)) := by
  unfold closeRight
  rw [← p.tensor_lift X Y, Pairings.closeRight_liftIso, Pairings.closeRight_tensor]
  rfl

/-- Closing `X ⊗ Y` on the left amounts to closing `X` and then `Y`. -/
theorem closeLeft_tensor (f : (X ⊗ Y) ⊗ A ⟶ (X ⊗ Y) ⊗ B) :
    p.closeLeft f =
      p.closeLeft (p.closeLeft ((α_ X Y A).inv ≫ f ≫ (α_ X Y B).hom)) := by
  change closeLeftWith (bidualCup (X := X ⊗ Y) (p.iso.app (X ⊗ Y))) (ε_ _ _) f = _
  rw [← p.tensor_lift X Y, Pairings.closeLeft_liftIso, Pairings.closeLeft_tensor]
  rfl

/-- Close the right strand of `f : X ⊗ Y ⟶ X ⊗ Y` first in the left trace. -/
theorem leftTrace_closeRight (f : X ⊗ Y ⟶ X ⊗ Y) :
    p.leftTrace (p.closeRight f) = p.leftTrace f := by
  change (leftQuantumTrace (p.closeRight f ≫ (p.iso.app X).hom)).asHom = _
  rw [leftQuantumTrace_eq_closure]
  exact (pivotalTrace_close_right p f).symm

/-- Close the left strand of `f : X ⊗ Y ⟶ X ⊗ Y` first in the right trace. -/
theorem rightTrace_closeLeft (f : X ⊗ Y ⟶ X ⊗ Y) :
    p.rightTrace (p.closeLeft f) = p.rightTrace f := by
  have t : p.iso.app (X ⊗ Y) = (p.iso.app X ⊗ᵢ p.iso.app Y) ≪≫ doubleDualTensor X Y :=
    Iso.ext (p.tensor X Y)
  change _ = bidualCup (X := X ⊗ Y) (p.iso.app (X ⊗ Y)) ≫ ((X ⊗ Y)ᘁ : C) ◁ f ≫ ε_ _ _
  rw [← dualQuantumTrace_eq_closure, t]
  exact (tensorRightClosure (p.iso.app X) (p.iso.app Y) f).symm

private theorem unit_lift : p.iso.app (𝟙_ C) = (Pairings.unit (C := C)).liftIso := by
  apply Iso.ext
  exact pivotal_unit_component p

/-- Closing the right strand labeled by `𝟙_ C` removes only the unitors. -/
theorem closeRight_unit (f : A ⊗ (𝟙_ C) ⟶ B ⊗ (𝟙_ C)) :
    p.closeRight f = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom := by
  unfold closeRight
  rw [p.unit_lift, Pairings.closeRight_liftIso]
  change closeRightWith (ρ_ (𝟙_ C)).inv (ρ_ (𝟙_ C)).hom f = _
  dsimp only [closeRightWith]
  monoidal

/-- Closing the left strand labeled by `𝟙_ C` removes only the unitors. -/
theorem closeLeft_unit (f : (𝟙_ C) ⊗ A ⟶ (𝟙_ C) ⊗ B) :
    p.closeLeft f = (λ_ A).inv ≫ f ≫ (λ_ B).hom := by
  change closeLeftWith (bidualCup (X := 𝟙_ C) (p.iso.app (𝟙_ C))) (ε_ _ _) f = _
  rw [p.unit_lift, Pairings.closeLeft_liftIso]
  change closeLeftWith (ρ_ (𝟙_ C)).inv (ρ_ (𝟙_ C)).hom f = _
  dsimp only [closeLeftWith]
  monoidal

/-- If the remaining strand is the unit, the partial closure is `p.leftTrace f`. -/
theorem closeRight_eq_leftTrace (f : X ⟶ X) :
    p.closeRight ((λ_ X).hom ≫ f ≫ (λ_ X).inv) = p.leftTrace f := by
  change _ = (leftQuantumTrace (f ≫ (p.iso.app X).hom)).asHom
  rw [leftQuantumTrace_eq_closure]
  dsimp only [closeRight, closeRightWith]
  monoidal

/-- If the remaining strand is the unit, the partial closure is `p.rightTrace f`. -/
theorem closeLeft_eq_rightTrace (f : X ⟶ X) :
    p.closeLeft ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv) = p.rightTrace f := by
  dsimp only [closeLeft, closeLeftWith, rightTrace]
  monoidal

/-- A spectator strand `Y` on the left passes unchanged through right closure. -/
theorem closeRight_whiskerLeft (Y : C) (f : A ⊗ X ⟶ B ⊗ X) :
    p.closeRight ((α_ Y A X).hom ≫ Y ◁ f ≫ (α_ Y B X).inv) =
      Y ◁ p.closeRight f := by
  dsimp only [closeRight, closeRightWith]
  monoidal

/-- A spectator strand `Y` on the right passes unchanged through left closure. -/
theorem closeLeft_whiskerRight (Y : C) (f : X ⊗ A ⟶ X ⊗ B) :
    p.closeLeft ((α_ X A Y).inv ≫ f ▷ Y ≫ (α_ X B Y).hom) =
      p.closeLeft f ▷ Y := by
  dsimp only [closeLeft, closeLeftWith]
  monoidal

/-- A disconnected right loop acts via the right unitor on the output of `f`. -/
theorem closeRight_tensorHom (f : A ⟶ B) (g : X ⟶ X) :
    p.closeRight (f ⊗ₘ g) = f ≫ (ρ_ B).inv ≫ B ◁ p.leftTrace g ≫ (ρ_ B).hom := by
  have h := p.closeRight_natural f (B ◁ g) (𝟙 B)
  rw [id_whiskerRight, Category.comp_id, Category.comp_id] at h
  rw [tensorHom_def, h]
  change _ = f ≫ (ρ_ B).inv ≫ B ◁ (leftQuantumTrace (g ≫ (p.iso.app X).hom)).asHom ≫ _
  rw [leftQuantumTrace_eq_closure]
  dsimp only [closeRight, closeRightWith]
  monoidal

/-- A disconnected left loop acts via the left unitor on the output of `f`. -/
theorem closeLeft_tensorHom (g : X ⟶ X) (f : A ⟶ B) :
    p.closeLeft (g ⊗ₘ f) = f ≫ (λ_ B).inv ≫ p.rightTrace g ▷ B ≫ (λ_ B).hom := by
  have h := p.closeLeft_natural f (g ▷ B) (𝟙 B)
  rw [whiskerLeft_id, Category.comp_id, Category.comp_id] at h
  rw [tensorHom_def', h]
  dsimp only [closeLeft, closeLeftWith, rightTrace]
  monoidal

variable {p}

/-- Move the exterior region across the seam between two coupons
`f : X ⟶ Y` and `g : Y ⟶ X`, reversing the side of the closure. -/
theorem IsTraceSpherical.changeCut (h : p.IsTraceSpherical) (f : X ⟶ Y) (g : Y ⟶ X) :
    p.leftTrace (f ≫ g) = p.rightTrace (g ≫ f) :=
  (pivotalEndTrace_cyclic p f g).trans (h _)

/-- Changing the exterior from the `X` side to the `Y` side agrees for
every two-strand coupon `f`, including non-decomposable ones. -/
theorem IsTraceSpherical.changeExterior (h : p.IsTraceSpherical) (f : X ⊗ Y ⟶ X ⊗ Y) :
    p.leftTrace (p.closeRight f) = p.rightTrace (p.closeLeft f) := by
  rw [leftTrace_closeRight, rightTrace_closeLeft, h]

end PivotalStructure
end CatLib
