/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:10:49 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SlotAction
public import CatLib.RepresentationTheory.OrientedBrauer.WireMotion

/-! # Summing the action of an external strand over the slots of a word -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {k : Type*} [CommRing k] {t : k} {σ : Option k} {X : Word t σ}
local notation "w" => word t σ
local notation "V" => strand t σ

variable (a : ∀ y : Bool, SlotAction X (strand t σ y))

def slotSum : ∀ l, X ⊗ w l ⟶ X ⊗ w l
  | [] => 0
  | y :: l => (a y).act (w l) + skipSlot X (V y) (slotSum l)

theorem slotSum_under (y : Bool) {l m : List Bool} (f : w l ⟶ w m)
    (h : X ◁ f ≫ slotSum a m = slotSum a l ≫ X ◁ f) :
    X ◁ V y ◁ f ≫ slotSum a (y :: m) = slotSum a (y :: l) ≫ X ◁ V y ◁ f := by
  rw [slotSum,slotSum,Preadditive.comp_add,Preadditive.add_comp,
    (a y).natural,skipSlot_natural _ _ h]

private theorem skipSlot_add {R : Word t σ} (Y : Word t σ) (d e : X ⊗ R ⟶ X ⊗ R) :
    skipSlot X Y (d+e) = skipSlot X Y d + skipSlot X Y e := by
  simp only [skipSlot,MonoidalPreadditive.whiskerLeft_add,Preadditive.add_comp,
    Preadditive.comp_add]

theorem slotSum_exchange (y z : Bool) (l : List Bool) :
    X ◁ exchange (V y) (V z) (w l) ≫ slotSum a (z :: y :: l) =
      slotSum a (y :: z :: l) ≫ X ◁ exchange (V y) (V z) (w l) := by
  simp only [slotSum,word,skipSlot_add,Preadditive.comp_add,Preadditive.add_comp]
  rw [(a z).pass,(a y).pass',skipSlot_exchange,add_left_comm]

theorem slotSum_push {y : Bool} {l m : List Bool} (p : Insert y l m) :
    X ◁ p.push t σ ≫ slotSum a m = slotSum a (y :: l) ≫ X ◁ p.push t σ := by
  induction p with
  | here => erw [Insert.push,whiskerLeft_id,Category.id_comp,Category.comp_id]
  | @there z l m p ih =>
    erw [Insert.push,whiskerLeft_comp,Category.assoc,slotSum_under a z (l := y :: l) (m := m) (p.push t σ) ih,
      ← Category.assoc,slotSum_exchange,Category.assoc]

/-- The two interactions with the legs of a cup cancel. -/
def KillsCup : Prop :=
  ∀ (y : Bool) (l : List Bool),
    X ◁ create (strandPair t σ y).coevaluation' (w l) ≫
      ((a y).act (V (dualColor σ y) ⊗ w l) +
      skipSlot X (V y) ((a (dualColor σ y)).act (w l))) = 0

theorem slotSum_cup (h : KillsCup a) (y : Bool) (l : List Bool) :
    X ◁ create (strandPair t σ y).coevaluation' (w l) ≫ slotSum a (y :: dualColor σ y :: l) =
      slotSum a l ≫ X ◁ create (strandPair t σ y).coevaluation' (w l) := by
  erw [slotSum,slotSum,skipSlot_add,← add_assoc,Preadditive.comp_add,h,zero_add,
    skipSlot_create]

theorem slotSum_fork (h : KillsCup a) (y : Bool) {l m : List Bool}
    (p : Insert (dualColor σ y) l m) :
    X ◁ fork t σ y p ≫ slotSum a (y :: m) = slotSum a l ≫ X ◁ fork t σ y p := by
  erw [fork,whiskerLeft_comp,Category.assoc,slotSum_under a y (l := dualColor σ y :: l) (m := m) (p.push t σ) (slotSum_push a p),
    ← Category.assoc,slotSum_cup a h,Category.assoc]

theorem slotSum_matching (h : KillsCup a) {l : List Bool} (b : Matching (dualColor σ) l) :
    X ◁ b.value t σ ≫ slotSum a l = 0 := by
  induction b with
  | nil => rw [slotSum,comp_zero]
  | pair y p b ih =>
    rw [Matching.value,whiskerLeft_comp,Category.assoc,slotSum_fork a h,← Category.assoc,ih,
      zero_comp]

end CatLib.OrientedBrauer
