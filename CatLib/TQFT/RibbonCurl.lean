module

public import CatLib.TQFT.RibbonMoves
public import CatLib.TQFT.PlanarClosure
public import CatLib.TensorCategory.Ribbon.Pairing
public import CatLib.FusionCategory.Center.Trace

/-!
# The framed Reidemeister I relations

Closing one output of `β(X,X)` back to the corresponding input gives `θ_X`.
The negative crossing gives `θ_X⁻¹`. We first pull an arbitrary map
`t : X ⟶ X` through a crossing with a chosen cap, then identify the
pivotal cap for the two signs.

See Reshetikhin and Turaev, *Ribbon graphs and their invariants derived
from quantum groups*, and EGNO, *Tensor Categories*, §8.10.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
namespace CatLib
open FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {X D : C}

/-- The snake with an incoming coupon `t` straightens to `t`. -/
theorem snake_with_map {W : C} (p : ExactPairing X D) (t : W ⟶ X) :
    (λ_ W).inv ≫ p.coevaluation' ▷ W ≫ (α_ X D W).hom ≫
      X ◁ (D ◁ t ≫ p.evaluation') ≫ (ρ_ X).hom = t := by
  rw [whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    ← Category.assoc (α_ X D X).hom, ← Category.assoc (p.coevaluation' ▷ X),
    p.evaluation_coevaluation']
  simp

variable [BraidedCategory C]

/-- Closing a positive crossing against `β(X,D) ≫ ε` leaves the coupon `t`. -/
theorem closeRightWith_braiding (p : ExactPairing X D) (t : X ⟶ X) :
    closeRightWith p.coevaluation' (t ▷ D ≫ (β_ X D).hom ≫ p.evaluation')
      (β_ X X).hom = t := by
  rw [braiding_naturality_left_assoc]
  calc
    _ = (ρ_ X).inv ≫ X ◁ p.coevaluation' ≫ (β_ X (X ⊗ D)).hom ≫ (α_ X D X).hom ≫
        X ◁ (D ◁ t ≫ p.evaluation') ≫ (ρ_ X).hom := by
      rw [braiding_tensor_right_hom]
      dsimp only [closeRightWith]
      monoidal
    _ = _ := by
      rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc,
        Iso.inv_hom_id_assoc, snake_with_map]

/-- The same straightening uses `β(D,X)⁻¹ ≫ ε` for a negative crossing. -/
theorem closeRightWith_braiding_inv (p : ExactPairing X D) (t : X ⟶ X) :
    closeRightWith p.coevaluation' (t ▷ D ≫ (β_ D X).inv ≫ p.evaluation')
      (β_ X X).inv = t := by
  rw [braiding_inv_naturality_left_assoc]
  calc
    _ = (ρ_ X).inv ≫ X ◁ p.coevaluation' ≫ (β_ (X ⊗ D) X).inv ≫ (α_ X D X).hom ≫
        X ◁ (D ◁ t ≫ p.evaluation') ≫ (ρ_ X).hom := by
      rw [braiding_tensor_left_inv]
      dsimp only [closeRightWith]
      monoidal
    _ = _ := by
      rw [braiding_inv_naturality_right_assoc, braiding_inv_tensorUnit_left, Category.assoc,
        Iso.inv_hom_id_assoc, snake_with_map]

variable [RigidCategory C]

/-- For a balanced category the cap of the induced pivot is `θ_X ▷ Xᘁ ≫ β ≫ ε`. -/
theorem BraidingTwist.bidualCap_eq (t : BraidingTwist C) (X : C) :
    bidualCap (X := X) (t.toPivotal.iso.app X) =
      t.θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ) := by
  change (t.θ.hom.app X ≫ (drinfeldIso X).hom) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) _ = _
  rw [comp_whiskerRight, Category.assoc]
  exact congrArg (t.θ.hom.app X ▷ (Xᘁ : C) ≫ ·) (drinfeldIso_evaluation X)

/-- A positive curl computes `θ_X` for the pivot induced by a twist. -/
theorem BraidingTwist.closeRight_braiding (t : BraidingTwist C) (X : C) :
    t.toPivotal.closeRight (β_ X X).hom = t.θ.hom.app X := by
  rw [PivotalStructure.closeRight, t.bidualCap_eq]
  exact closeRightWith_braiding (inferInstance : ExactPairing X (Xᘁ : C)) _

namespace RibbonStructure
variable (r : RibbonStructure C)
local notation "P" => r.toBraidingTwist.toPivotal

/-- On an arbitrary dual pair the two signed descriptions of the opposite cap agree. -/
theorem signed_caps (p : ExactPairing X D) :
    r.θ.hom.app X ▷ D ≫ (β_ X D).hom ≫ p.evaluation' =
      r.θ.inv.app X ▷ D ≫ (β_ D X).inv ≫ p.evaluation' := by
  have h := r.θ.hom.naturality p.evaluation'
  change p.evaluation' ≫ r.θ.hom.app (𝟙_ C) = r.θ.hom.app (D ⊗ X) ≫ p.evaluation' at h
  rw [twist_tensorUnit] at h
  change p.evaluation' ≫ 𝟙 (𝟙_ C) = _ at h
  rw [Category.comp_id, r.tensor] at h
  conv_rhs => rw [h]
  simp only [doubleBraiding, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_def', ← braiding_naturality_left_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id_app, id_whiskerRight, Category.id_comp]
  exact (braiding_naturality_left_assoc (r.θ.hom.app X) D p.evaluation').trans
    (congrArg ((β_ X D).hom ≫ ·) (r.twist_evaluation p))

/-- The inverse twist and negative crossing also give the pivotal cap. -/
theorem bidualCap_eq_inv (X : C) :
    bidualCap (X := X) ((P).iso.app X) =
      r.θ.inv.app X ▷ (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv ≫ ε_ X (Xᘁ) := by
  rw [r.toBraidingTwist.bidualCap_eq]
  exact r.signed_caps (inferInstance : ExactPairing X (Xᘁ : C))

/-- A negative curl computes `θ_X⁻¹`. -/
theorem closeRight_braiding_inv (X : C) :
    (P).closeRight (β_ X X).inv = r.θ.inv.app X := by
  rw [PivotalStructure.closeRight, r.bidualCap_eq_inv]
  exact closeRightWith_braiding_inv (inferInstance : ExactPairing X (Xᘁ : C)) _

end RibbonStructure

namespace TQFT
variable {ι : Type*} {Q : Word ι → Word ι → Type*} (F : ι → C) (r : RibbonStructure C)
    (a : Planar.Assignment F Q)
local notation "E" => Word.eval F
local notation "P" => r.toBraidingTwist.toPivotal
local infixr:80 " ≫ₚ " => Planar.seq

/-- Express the reversed cap with an explicit transport `X⁺⁺ → X`. -/
theorem Word.cap_reverse (X : Word ι) :
    Word.cap F P (Word.reverse X) =
      eqToHom (congrArg E (Word.reverse_reverse X)) ▷ E (Word.reverse X) ≫
      r.θ.hom.app (E X) ▷ E (Word.reverse X) ≫ (β_ (E X) (E (Word.reverse X))).hom ≫
      Word.cap F P X := by
  let D := E (Word.reverse X)
  let d := Word.reversal F P X
  let e := eqToIso (congrArg E (Word.reverse_reverse X))
  change (Word.reversal F P (Word.reverse X)).hom ▷ D ≫ ε_ D (Dᘁ) =
    e.hom ▷ D ≫ r.θ.hom.app (E X) ▷ D ≫ (β_ (E X) D).hom ≫ d.hom ▷ E X ≫ ε_ (E X) (E X)ᘁ
  rw [Word.reversal_reverse]
  change (e.hom ≫ (P).iso.hom.app (E X) ≫ d.homᘁ) ▷ D ≫ _ = _
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation]
  erw [← whisker_exchange_assoc ((P).iso.hom.app (E X)) d.hom]
  change e.hom ▷ D ≫ E X ◁ d.hom ≫ bidualCap (X := E X) ((P).iso.app (E X)) = _
  rw [r.toBraidingTwist.bidualCap_eq]
  erw [whisker_exchange_assoc (r.θ.hom.app (E X)) d.hom, braiding_naturality_right_assoc]
  rfl

/-- A negative crossing and inverse twist give the same reversed cap. -/
theorem Word.cap_reverse_neg (X : Word ι) :
    Word.cap F P (Word.reverse X) =
      eqToHom (congrArg E (Word.reverse_reverse X)) ▷ E (Word.reverse X) ≫
      r.θ.inv.app (E X) ▷ E (Word.reverse X) ≫ (β_ (E (Word.reverse X)) (E X)).inv ≫
      Word.cap F P X := by
  rw [Word.cap_reverse]
  exact congrArg (_ ≫ ·) (r.signed_caps (Word.pairing F P X))

namespace RibbonDiagram

/-- A positive turn followed by a crossing into the cap `X⁺ ⊗ X → 𝟙`. -/
def capPos (X : Word ι) : RibbonDiagram Q (X ⊗ Word.reverse X) (𝟙_ (Word ι)) :=
  (twist X 1).right (Word.reverse X) ≫ₚ over X (Word.reverse X) ≫ₚ Planar.cap X

/-- The same reversed bend drawn with the inverse turn and negative crossing. -/
def capNeg (X : Word ι) : RibbonDiagram Q (X ⊗ Word.reverse X) (𝟙_ (Word ι)) :=
  (twist X (-1)).right (Word.reverse X) ≫ₚ under X (Word.reverse X) ≫ₚ Planar.cap X

/-- A positive self-crossing with its right strand closed back on itself. -/
def curlPos (X : Word ι) : RibbonDiagram Q X X := (over X X).closeRight

/-- A negative self-crossing with the same right closure. -/
def curlNeg (X : Word ι) : RibbonDiagram Q X X := (under X X).closeRight

/-- Remove the wire `X → X⁺⁺` by cancelling the transport on the cap. -/
theorem eval_capPos (X : Word ι) :
    eval F r a (capPos X) = eval F r a (Planar.oppositeCap X) := by
  simp only [eval, capPos, Planar.oppositeCap, Planar.eval_seq, Planar.eval_right]
  let e := eqToIso (congrArg E (Word.reverse_reverse X))
  have he : eval F r a (Planar.wire (eqToHom (Word.reverse_reverse X).symm)) = e.inv := by
    simp only [eval, Planar.eval, eqToHom_map]
    rfl
  change (r.framing 1).hom.app (E X) ▷ E (Word.reverse X) ≫
    (β_ (E X) (E (Word.reverse X))).hom ≫ Word.cap F P X =
    eval F r a (Planar.wire (eqToHom (Word.reverse_reverse X).symm)) ▷ E (Word.reverse X) ≫
      Word.cap F P (Word.reverse X)
  rw [he, r.framing_one, Word.cap_reverse, ← comp_whiskerRight_assoc]
  rw [show e.inv ≫ eqToHom (congrArg E (Word.reverse_reverse X)) = 𝟙 _ from e.inv_hom_id,
    id_whiskerRight, Category.id_comp]

/-- Inverting both the crossing and the turn preserves the reversed bend. -/
theorem eval_capNeg (X : Word ι) :
    eval F r a (capNeg X) = eval F r a (Planar.oppositeCap X) := by
  rw [← eval_capPos]
  simp only [eval, capPos, capNeg, Planar.eval_seq, Planar.eval_right]
  change (r.framing (-1)).hom.app (E X) ▷ E (Word.reverse X) ≫
    (β_ (E (Word.reverse X)) (E X)).inv ≫ Word.cap F P X =
      (r.framing 1).hom.app (E X) ▷ E (Word.reverse X) ≫
      (β_ (E X) (E (Word.reverse X))).hom ≫ Word.cap F P X
  rw [r.framing_neg, r.framing_one]
  exact (r.signed_caps (Word.pairing F P X)).symm

/-- Framed Reidemeister I for a positive crossing, `curl⁺ = θ`. -/
theorem eval_curlPos (X : Word ι) :
    eval F r a (curlPos X) = eval F r a (twist X 1) := by
  rw [eval_twist, r.framing_one]
  unfold eval curlPos
  rw [Planar.eval_closeRight]
  exact r.toBraidingTwist.closeRight_braiding (E X)

/-- Framed Reidemeister I for a negative crossing, `curl⁻ = θ⁻¹`. -/
theorem eval_curlNeg (X : Word ι) :
    eval F r a (curlNeg X) = eval F r a (twist X (-1)) := by
  rw [eval_twist, r.framing_neg, r.framing_one]
  unfold eval curlNeg
  rw [Planar.eval_closeRight]
  exact r.closeRight_braiding_inv (E X)

end RibbonDiagram
end TQFT
end CatLib
