/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:12:31 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SlotSum
public import CatLib.RepresentationTheory.OrientedBrauer.WireContraction

/-! # Cancellation of the two interactions with a cup

An external strand exchanges with strands of its own color and contracts
with strands of the dual color. In the presence of a form both terms
occur. The minus sign ensures that the contributions of the two legs
of each cup cancel, including for an alternating form.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

variable {k : Type*} [CommRing k] (t : k) (σ : Option k)
local notation "w" => word t σ
local notation "V" => strand t σ
local notation "d" => dualColor σ

def crossSlot (x y : Bool) : SlotAction (V x) (V y) :=
  if h : x = y then h ▸ SlotAction.swap (V x) else SlotAction.zero _ _

def joinSlot (x y : Bool) : SlotAction (V x) (V y) :=
  if h : y = d x then SlotAction.join (pair t σ h).coevaluation' (cap t σ h)
  else SlotAction.zero _ _

def casimir (x y : Bool) := SlotAction.sub (crossSlot t σ x y) (joinSlot t σ x y)

theorem crossSlot_self (x : Bool) : crossSlot t σ x x = SlotAction.swap (V x) := by
  simp [crossSlot]

private theorem exchange_cancel_join (x y : Bool) (l : List Bool) :
    V x ◁ create (strandPair t σ y).coevaluation' (w l) ≫
        (crossSlot t σ x y).act (V (d y) ⊗ w l) =
      V x ◁ create (strandPair t σ y).coevaluation' (w l) ≫
        skipSlot (V x) (V y) ((joinSlot t σ x (d y)).act (w l)) := by
  by_cases h : x = y
  · subst y
    rw [crossSlot_self,joinSlot,dite_eq_left rfl]
    let u := (strandPair t σ x).coevaluation'
    change V x ◁ create u (w l) ≫ exchange (V x) (V x) _ =
      V x ◁ create u (w l) ≫ exchange (V x) (V x) _ ≫
        V x ◁ (contract (cap t σ (x := x) rfl) (w l) ≫ create u (w l)) ≫ exchange _ _ _
    have e := fork_tail_cross t σ x l
    rw [fork_there,fork_here] at e
    rw [whiskerLeft_comp,Category.assoc,← Category.assoc,← Category.assoc]
    erw [e,Category.id_comp]
  · have ne : d y ≠ d x := fun e => h (by simpa using congrArg (dualColor σ) e.symm)
    simp [crossSlot,joinSlot,h,ne,SlotAction.zero,skipSlot]

private theorem join_cancel_exchange_aux (x y : Bool) (g : x = d y) (h : y = d x)
    (R : Word t σ) :
    V x ◁ create (pair t σ g).coevaluation' R ≫
        contract (cap t σ h) (V x ⊗ R) ≫ create (pair t σ h).coevaluation' (V x ⊗ R) =
      V x ◁ create (pair t σ g).coevaluation' R ≫
        skipSlot (V x) (V y) (exchange (V x) (V x) R) := by
  rw [skipSlot,exchange_create_assoc,cup_exchange,cup_reverse t σ g h,cap_reverse t σ h g]
  let := pair t σ g
  have e := snake_second (X := V y) (Y := V x) R
  have scale {A B : Word t σ} (a : k) (v : A ⊗ B ⟶ 𝟙_ _) (Z : Word t σ) :
      contract (a • v) Z = a • contract v Z := by
    unfold contract
    rw [MonoidalLinear.smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]
  erw [scale,← Category.assoc,Linear.comp_smul,e,Linear.smul_comp,Category.id_comp]
  unfold create
  rw [MonoidalLinear.smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]

private theorem join_cancel_exchange (x y : Bool) (l : List Bool) :
    V x ◁ create (strandPair t σ y).coevaluation' (w l) ≫
        (joinSlot t σ x y).act (V (d y) ⊗ w l) =
      V x ◁ create (strandPair t σ y).coevaluation' (w l) ≫
        skipSlot (V x) (V y) ((crossSlot t σ x (d y)).act (w l)) := by
  by_cases h : x = d y
  · subst x
    rw [joinSlot,dite_eq_left (dualColor_eq σ (x := y) rfl),crossSlot_self]
    exact join_cancel_exchange_aux t σ _ y rfl (dualColor_eq σ (x := y) rfl) _
  · have ne : y ≠ d x := fun e => h (dualColor_eq σ e)
    simp [crossSlot,joinSlot,h,ne,SlotAction.zero,skipSlot]

private theorem skip_sub (X Y R : Word t σ) (u v : X ⊗ R ⟶ X ⊗ R) :
    skipSlot X Y (u - v) = skipSlot X Y u - skipSlot X Y v := by
  unfold skipSlot
  rw [show Y ◁ (u-v) = Y ◁ u - Y ◁ v from (tensorLeft Y).map_sub,
    Preadditive.sub_comp,Preadditive.comp_sub]

theorem casimir_killsCup (x : Bool) : KillsCup (casimir t σ x) := by
  intro y l
  simp only [casimir,SlotAction.sub,skip_sub,Preadditive.comp_add,Preadditive.comp_sub]
  rw [exchange_cancel_join,join_cancel_exchange]
  abel

end CatLib.OrientedBrauer
