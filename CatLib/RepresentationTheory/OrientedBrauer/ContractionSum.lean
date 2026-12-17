/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:13:34 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Casimir

/-! # The contribution of contractions lowers the word length -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type*} [CommRing k] {t : k} {σ : Option k}
local notation "w" => word t σ
local notation "V" => strand t σ

private inductive Short (X : Word t σ) (n : ℕ) : (X ⟶ X) → Prop
  | zero : Short X n 0
  | add {u v} : Short X n u → Short X n v → Short X n (u + v)
  | factor {l : List Bool} (h : l.length < n) (a : X ⟶ w l) (b : w l ⟶ X) :
      Short X n (a ≫ b)

private theorem Short.skip {X R : Word t σ} (y : Bool) {n : ℕ} {g : X ⊗ R ⟶ X ⊗ R}
    (h : Short (X ⊗ R) n g) : Short (X ⊗ V y ⊗ R) (n+1) (skipSlot X (V y) g) := by
  induction h with
  | zero => simp [skipSlot,Short.zero]
  | add _ _ i j =>
    simp only [skipSlot,MonoidalPreadditive.whiskerLeft_add,Preadditive.comp_add,
      Preadditive.add_comp]
    exact .add i j
  | @factor l h a b =>
    rw [skipSlot,whiskerLeft_comp,Category.assoc,← Category.assoc]
    exact .factor (l := y :: l) (Nat.succ_lt_succ h) _ _

variable (t σ) in
private theorem short_join (x : Bool) (l : List Bool) :
    Short (V x ⊗ w l) (l.length+1) (slotSum (joinSlot t σ x) l) := by
  induction l with
  | nil => rw [slotSum]; exact .zero
  | cons y l ih =>
    rw [slotSum]
    refine .add ?_ (ih.skip y)
    unfold joinSlot
    split
    · exact .factor (l := l) (by simp; omega) _ _
    · exact .zero

variable (t σ) in
theorem casimir_split (x : Bool) (l : List Bool) :
    slotSum (casimir t σ x) l = slotSum (crossSlot t σ x) l - slotSum (joinSlot t σ x) l := by
  induction l with
  | nil => simp [slotSum]
  | cons y l ih =>
    rw [slotSum,ih,slotSum,slotSum]
    dsimp only [casimir,SlotAction.sub,skipSlot]
    rw [show V y ◁ (slotSum (crossSlot t σ x) l - slotSum (joinSlot t σ x) l) =
      V y ◁ slotSum (crossSlot t σ x) l - V y ◁ slotSum (joinSlot t σ x) l from
        (tensorLeft (V y)).map_sub,Preadditive.sub_comp,Preadditive.comp_sub]
    abel

theorem join_zero {x : Bool} {l : List Bool} (f : 𝟙_ (Word t σ) ⟶ w (x :: l))
    (h : ∀ m : List Bool, m.length < l.length+1 → ∀ g : w (x :: l) ⟶ w m, f ≫ g = 0) :
    f ≫ slotSum (joinSlot t σ x) l = 0 := by
  suffices e : ∀ g, Short (V x ⊗ w l) (l.length+1) g → f ≫ g = 0 from
    e _ (short_join t σ x l)
  intro g hg
  induction hg with
  | zero => rw [comp_zero]
  | add _ _ i j => rw [Preadditive.comp_add,i,j,add_zero]
  | factor lt a b => rw [← Category.assoc,h _ lt,zero_comp]

end CatLib.OrientedBrauer
