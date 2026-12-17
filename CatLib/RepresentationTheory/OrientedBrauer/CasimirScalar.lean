/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:13:26 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Casimir
public import CatLib.RepresentationTheory.OrientedBrauer.TraceWeights

/-! # Scalar action on the invariant tensors

Move the partner of the first strand to the front. The interactions
with all other pairs vanish. Its own pair contributes one closed loop,
and in the signed cases an exchange with the sign of the form.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

variable {k : Type} [Field k] {t : k} {σ : Option k}
local notation "w" => word t σ
local notation "V" => strand t σ
local notation "d" => dualColor σ

variable (t σ) in
private theorem cross_cup (x : Bool) (l : List Bool) :
    create (strandPair t σ x).coevaluation' (w l) ≫ (crossSlot t σ x (d x)).act (w l) =
      σ.getD 0 • create (strandPair t σ x).coevaluation' (w l) := by
  cases σ with
  | none =>
    have ne : x ≠ dualColor (none : Option k) x := by cases x <;> simp [dualColor]
    simp [crossSlot,ne,SlotAction.zero]
  | some s =>
    change _ ≫ (crossSlot t (some s) x x).act _ = _
    rw [crossSlot_self]
    have e := fork_transpose t (some s) x l
    rw [fork_here] at e
    exact e

variable (t σ) in
private theorem local_cup (x : Bool) (l : List Bool) :
    create (strandPair t σ x).coevaluation' (w l) ≫ (casimir t σ x (d x)).act (w l) =
      (σ.getD 0 - t) • create (strandPair t σ x).coevaluation' (w l) := by
  have e := fork_circle t σ x l
  rw [fork_here] at e
  unfold casimir
  rw [joinSlot,dite_eq_left rfl]
  dsimp only [SlotAction.sub,SlotAction.join]
  erw [Preadditive.comp_sub,cross_cup,← Category.assoc,e,
    Linear.smul_comp,Category.id_comp,sub_smul]

private theorem remote_cup (x : Bool) {l : List Bool} (b : Matching (d) l) :
    b.value t σ ≫ create (strandPair t σ x).coevaluation' (w l) ≫
      skipSlot (V x) (V (d x)) (slotSum (casimir t σ x) l) = 0 := by
  rw [skipSlot,← create_natural_assoc,exchange_natural_assoc,← whiskerLeft_comp_assoc,
    slotSum_matching _ (casimir_killsCup t σ x),MonoidalPreadditive.whiskerLeft_zero]
  simp

private theorem casimir_matching (x : Bool) {l : List Bool} (a : Matching (d) (x :: l)) :
    a.value t σ ≫ slotSum (casimir t σ x) l = (σ.getD 0 - t) • a.value t σ := by
  cases a with
  | pair _ p b =>
    rw [Matching.value,fork,Category.assoc,Category.assoc,slotSum_push,slotSum,
      ← Category.assoc (create _ _),← Category.assoc (b.value _ _),Preadditive.comp_add,
      local_cup,Preadditive.comp_add,remote_cup,add_zero,Linear.comp_smul,
      Linear.smul_comp,Category.assoc]

theorem casimir_scalar {x : Bool} {l : List Bool} (c : Canonical σ (x :: l))
    (f : 𝟙_ (Word t σ) ⟶ w (x :: l)) :
    f ≫ slotSum (casimir t σ x) l = (σ.getD 0 - t) • f := by
  have h : f ∈ cups t σ (x :: l) := by rw [canonical_cups t c]; trivial
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,rfl⟩ := h
    exact casimir_matching _ a
  | zero => simp
  | add f g _ _ i j => rw [Preadditive.add_comp,i,j,smul_add]
  | smul a f _ i => rw [Linear.smul_comp,i,smul_comm]

end CatLib.OrientedBrauer
