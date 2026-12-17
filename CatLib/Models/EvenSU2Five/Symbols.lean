/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenSU2Five.Coefficients
public import CatLib.FusionCategory.FusionChannels.Duality
import Mathlib.Tactic

/-! # Recoupling the integer spins at level five

The simple labels are spins 0, 1 and 2. The entries below are the real
quantum 6j symbols in the orthogonal gauge of Gils et al., Appendix C.
The integer arrays give rows and columns in increasing intermediate spin.
Zero denotes a forbidden channel. The verification uses exact arithmetic
in the cubic basis and the two real square roots.
-/

@[expose] public section
namespace CatLib.EvenSU2Five
open CatLib

def allows (a b c : Fin 3) : Bool :=
  decide (a.val ≤ b.val+c.val ∧ b.val ≤ a.val+c.val ∧ c.val ≤ a.val+b.val ∧ a.val+b.val+c.val ≤ 5)

def channels : FusionChannels (Fin 3) where
  unit := 0
  allows := allows
  unit_left := by decide
  unit_right := by decide

def value : ℕ → Entry
  | 1 => .one
  | 2 => .term ⟨-1, -1, 1⟩ false false
  | 3 => .term ⟨1, 1, -1⟩ false true
  | 4 => .term ⟨-1, -1, 1⟩ true false
  | 5 => .term ⟨2, -1, 0⟩ false false
  | 6 => .term ⟨0, 2, -1⟩ true true
  | 7 => .term ⟨0, 2, -1⟩ false false
  | 8 => .term ⟨1, -1, 0⟩ false false
  | 9 => .term ⟨-1, 1, 0⟩ false false
  | 10 => .term ⟨2, 1, -1⟩ true false
  | 11 => .term ⟨-2, -1, 1⟩ true false
  | 12 => .term ⟨1, 1, -1⟩ true true
  | 13 => .term ⟨1, 1, -1⟩ false false
  | 14 => .term ⟨2, 1, -1⟩ false false
  | 15 => .term ⟨-2, -1, 1⟩ false true
  | 16 => .term ⟨-2, -1, 1⟩ false false
  | _ => .zero

def block : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ
  | 1, 1, 1, 0 => ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | 1, 1, 1, 1 => ![![2, 3, 4], ![3, 5, 6], ![4, 6, 7]]
  | 1, 1, 1, 2 => ![![0, 0, 0], ![0, 8, 4], ![0, 4, 9]]
  | 1, 1, 2, 0 => ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]
  | 1, 1, 2, 1 => ![![0, 0, 0], ![0, 8, 4], ![0, 4, 9]]
  | 1, 1, 2, 2 => ![![0, 10, 3], ![0, 3, 11], ![0, 0, 0]]
  | 1, 2, 1, 0 => ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | 1, 2, 1, 1 => ![![0, 0, 0], ![0, 8, 4], ![0, 4, 9]]
  | 1, 2, 1, 2 => ![![0, 0, 0], ![0, 2, 12], ![0, 12, 13]]
  | 1, 2, 2, 0 => ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]
  | 1, 2, 2, 1 => ![![0, 0, 0], ![10, 3, 0], ![3, 11, 0]]
  | 1, 2, 2, 2 => ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | 2, 1, 1, 0 => ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]
  | 2, 1, 1, 1 => ![![0, 0, 0], ![0, 8, 4], ![0, 4, 9]]
  | 2, 1, 1, 2 => ![![0, 0, 0], ![10, 3, 0], ![3, 11, 0]]
  | 2, 1, 2, 0 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  | 2, 1, 2, 1 => ![![0, 0, 0], ![0, 2, 12], ![0, 12, 13]]
  | 2, 1, 2, 2 => ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | 2, 2, 1, 0 => ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]
  | 2, 2, 1, 1 => ![![0, 10, 3], ![0, 3, 11], ![0, 0, 0]]
  | 2, 2, 1, 2 => ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | 2, 2, 2, 0 => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  | 2, 2, 2, 1 => ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | 2, 2, 2, 2 => ![![14, 15, 0], ![15, 16, 0], ![0, 0, 0]]
  | _, _, _, _ => fun _ _ => 0

def allowedPaths (a b c d u v : Fin 3) : Bool :=
  allows a b u && allows u c d && allows b c v && allows a v d

def entry (a b c d u v : Fin 3) : Entry :=
  if a = 0 ∨ b = 0 ∨ c = 0 then
    if allowedPaths a b c d u v then .one else .zero
  else value (block a b c d u v)

noncomputable def symbol (a b c d u v : Fin 3) : ℂ := ((entry a b c d u v).val parameters : ℝ)

/-- Three products in a row or column must sum to the relevant diagonal entry. -/
def orthogonalRow (a b c d u v : Fin 3) : Prop :=
  let term (z) := (entry a b c d u z).mul (entry a b c d v z)
  Entry.SumEq (term 0) (term 1) (term 2) (if u=v ∧ (allows a b u && allows u c d) then .one else .zero)

def orthogonalColumn (a b c d u v : Fin 3) : Prop :=
  let term (z) := (entry a b c d z u).mul (entry a b c d z v)
  Entry.SumEq (term 0) (term 1) (term 2) (if u=v ∧ (allows b c u && allows a u d) then .one else .zero)

/-- Both bracketings of a four-spin matrix entry in the pentagon. -/
def pentagonEntry (a b c d e x p z t : Fin 3) : Prop :=
  let term (y) := ((entry a b c p x y).mul (entry a y d e p t)).mul (entry b c d t y z)
  Entry.SumEq (term 0) (term 1) (term 2) ((entry x c d e p z).mul (entry a b z e x t))

instance (a b c d u v : Fin 3) : Decidable (orthogonalRow a b c d u v) := by unfold orthogonalRow; infer_instance
instance (a b c d u v : Fin 3) : Decidable (orthogonalColumn a b c d u v) := by unfold orthogonalColumn; infer_instance
instance (a b c d e x p z t : Fin 3) : Decidable (pentagonEntry a b c d e x p z t) := by unfold pentagonEntry; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem entries_supported : ∀ a b c d u v, allowedPaths a b c d u v = false → entry a b c d u v = .zero := by decide
theorem entries_triangle : ∀ a b d, allows a b d → entry a 0 b d a b = .one := by decide
theorem entries_rows : ∀ a b c d u v, orthogonalRow a b c d u v := by decide
theorem entries_columns : ∀ a b c d u v, orthogonalColumn a b c d u v := by decide

end CatLib.EvenSU2Five
