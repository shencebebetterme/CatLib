/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:07:11 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Normalized
public import CatLib.Models.RankFour.Catalog
public import CatLib.TensorCategory.Recoupling.Pentagon
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Recoupling on the even part at level six

The catalogue ordering is `1, g, X, Y`. The invertible object `g`
interchanges `X` and `Y`, and `X ⊗ X = 1 + X + Y`. We keep the full
pentagon, including its zero extensions, throughout the reduction.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open FSymbol

abbrev Label := Fin 4
abbrev Symbol := Recoupling.FSymbol Label ℂ
abbrev allows (a b c : Label) := Model.adjointSU2Level6.table a b c = 1

theorem unit_left : ∀ a b, allows 0 a b ↔ a = b := by decide
theorem unit_right : ∀ a b, allows a 0 b ↔ a = b := by decide

/-- Conditions inherited from an actual unital realization in chosen bases. -/
structure Admissible (F : Symbol) : Prop where
  support : Supported allows F
  pent : FSymbol.Pentagon F
  triangle : Normalized allows 0 F
  inv : ∃ G, IsInverse allows F G
  vacuum : F 2 2 2 2 0 0 ≠ 0

namespace Admissible
variable {F : Symbol} (h : Admissible F)
include h

theorem left (a b c : Label) (ok : allows a b c := by decide) :
    F 0 a b c a c = 1 :=
  h.triangle.left_unit h.pent h.support h.inv.choose_spec unit_left ok

theorem right (a b c : Label) (ok : allows a b c := by decide) :
    F a b 0 c c b = 1 :=
  h.triangle.right_unit h.pent h.support h.inv.choose_spec unit_right ok

theorem mid (a b c : Label) (ok : allows a b c := by decide) :
    F a 0 b c a b = 1 := h.triangle a b c ok

theorem scalar (a b c d i j : Label)
    (ok : allows a b i ∧ allows i c d ∧ (∀ t, allows b c t → allows a t d → t = j) := by decide) :
    F a b c d i j ≠ 0 := h.inv.choose_spec.ne_zero h.support ok.1 ok.2.1 ok.2.2

theorem off (a b c d i j : Label)
    (bad : ¬(allows a b i ∧ allows i c d ∧ allows b c j ∧ allows a j d) := by decide) :
    F a b c d i j = 0 := h.support.eq_zero bad

/-- Pentagon with one admissible intermediate label on its long side. -/
theorem path (a b c d e x p z t y : Label)
    (only : ∀ u, allows b c u → allows a u p → allows u d t → u = y := by decide) :
    F x c d e p z * F a b z e x t =
      F a b c p x y * F a y d e p t * F b c d t y z := by
  rw [h.pent,Finset.sum_eq_single y]
  · intro u _ ne
    by_contra hn
    have q := h.support _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have r := h.support _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    exact ne (only _ q.2.2.1 q.2.2.2 r.2.2.1)
  · simp

theorem first_channel : F 2 2 2 2 0 2 ≠ 0 := by
  have w := h.path 2 2 2 2 2 0 2 2 0 2
  rw [h.left 2 2 2,one_mul] at w
  exact left_ne_zero_of_mul (left_ne_zero_of_mul (w ▸ h.vacuum))

theorem second_channel : F 2 2 2 2 0 3 ≠ 0 := by
  have w := h.path 2 2 2 3 2 0 2 2 0 3
  rw [h.left 2 3 2,one_mul] at w
  exact left_ne_zero_of_mul (left_ne_zero_of_mul (w ▸ h.vacuum))

end Admissible
end CatLib.RankFour.AdjointSix
