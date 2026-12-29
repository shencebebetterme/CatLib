/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:13:17 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Channels

/-! # Reduction to the tensor cube of a single noninvertible

In a pentagon having one invertible input, the long path has a unique
intermediate label. The other factors are one-dimensional blocks. Hence
the blocks with an invertible input, together with those of `X ⊗ X ⊗ X`,
determine every coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix

/-- Tensoring with the unique nontrivial invertible. -/
def toggle : Label → Label := ![1,0,3,2]

theorem toggle_left : ∀ a b, allows 1 a b ↔ a = toggle b := by decide
theorem toggle_right : ∀ a b, allows a 1 b ↔ a = toggle b := by decide

theorem first_shift : ∀ a b d, allows a b d → allows (toggle a) b (toggle d) := by decide
theorem last_shift : ∀ a b d, allows a b d → allows a (toggle b) (toggle d) := by decide

namespace Admissible
variable {F G : Symbol} (h : Admissible F)
include h

theorem moveLeft (b c d x y : Label) :
    F 3 b c d x y * F 1 2 y d 3 (toggle d) =
      F 1 2 b x 3 (toggle x) * F 1 (toggle x) c d x (toggle d) *
      F 2 b c (toggle d) (toggle x) y :=
  h.path _ _ _ _ _ _ _ _ _ _ (fun _ _ p _ => (toggle_left _ _).mp p)

theorem moveMiddle (a c d x y : Label) :
    F (toggle a) 2 c d x (toggle y) * F a 1 (toggle y) d (toggle a) y =
      F a 1 2 x (toggle a) 3 * F a 3 c d x y * F 1 2 c y 3 (toggle y) :=
  h.path _ _ _ _ _ _ _ _ _ _ (fun _ p _ _ => (show ∀ u, allows 1 2 u → u = 3 by decide) _ p)

theorem moveRight (a b d x y : Label) :
    F x 2 1 d (toggle d) 3 * F a b 3 d x y =
      F a b 2 (toggle d) x (toggle y) * F a (toggle y) 1 d (toggle d) y *
      F b 2 1 y (toggle y) 3 :=
  h.path _ _ _ _ _ _ _ _ _ _ (fun _ _ _ p => (toggle_right _ _).mp p)

/-- The unit blocks carry no information beyond the support. -/
theorem unit_eq (g : Admissible G) (a b c d x y : Label) (u : a = 0 ∨ b = 0 ∨ c = 0) :
    F a b c d x y = G a b c d x y := by
  by_cases ok : allows a b x ∧ allows x c d ∧ allows b c y ∧ allows a y d
  · obtain ⟨l,m,n,p⟩ := ok
    rcases u with rfl|rfl|rfl
    · obtain rfl := (unit_left _ _).mp l
      obtain rfl := (unit_left _ _).mp p
      exact (h.left _ _ _ m).trans (g.left _ _ _ m).symm
    · obtain rfl := (unit_right _ _).mp l
      obtain rfl := (unit_left _ _).mp n
      exact (h.mid _ _ _ m).trans (g.mid _ _ _ m).symm
    · obtain rfl := (unit_right _ _).mp m
      obtain rfl := (unit_right _ _).mp n
      exact (h.right _ _ _ l).trans (g.right _ _ _ l).symm
  · exact (h.support.eq_zero ok).trans (g.support.eq_zero ok).symm

/-- It suffices to compare the blocks touching the nontrivial invertible
and the recoupling of the triple of label two. -/
theorem ext (g : Admissible G)
    (known : ∀ a b c d x y, a = 1 ∨ b = 1 ∨ c = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 2) →
      F a b c d x y = G a b c d x y) : F = G := by
  have first (a d x y : Label) : F a 2 2 d x y = G a 2 2 d x y := by
    fin_cases a
    · exact h.unit_eq g _ _ _ _ _ _ (.inl rfl)
    · exact known _ _ _ _ _ _ (.inl rfl)
    · exact known _ _ _ _ _ _ (by decide)
    change F 3 2 2 d x y = G 3 2 2 d x y
    by_cases ok : allows 3 2 x ∧ allows x 2 d ∧ allows 2 2 y ∧ allows 3 y d
    · apply mul_right_cancel₀ (g.scalar 1 2 y d 3 (toggle d)
        ⟨by decide,ok.2.2.2,fun _ _ p => (toggle_left _ _).mp p⟩)
      have e := h.moveLeft 2 2 d x y
      rw [known 1 _ _ _ _ _ (.inl rfl), known 1 _ _ _ _ _ (.inl rfl),
        known 1 _ _ _ _ _ (.inl rfl), known 2 2 2 _ _ _ (by decide)] at e
      exact e.trans (g.moveLeft _ _ _ _ _).symm
    · exact (h.support.eq_zero ok).trans (g.support.eq_zero ok).symm
  have middle (a b d x y : Label) : F a b 2 d x y = G a b 2 d x y := by
    fin_cases b
    · exact h.unit_eq g _ _ _ _ _ _ (.inr (.inl rfl))
    · exact known _ _ _ _ _ _ (.inr (.inl rfl))
    · exact first _ _ _ _
    change F a 3 2 d x y = G a 3 2 d x y
    by_cases ok : allows a 3 x ∧ allows x 2 d ∧ allows 3 2 y ∧ allows a y d
    · have l : allows (toggle a) 2 x :=
        (show ∀ a x, allows a 3 x → allows (toggle a) 2 x by decide) a x ok.1
      apply mul_left_cancel₀ (g.scalar a 1 2 x (toggle a) 3
        ⟨(by decide : ∀ i, allows i 1 (toggle i)) _,l,
        fun _ p _ => (by decide : ∀ u, allows 1 2 u → u = 3) _ p⟩)
      apply mul_right_cancel₀ (g.scalar 1 2 2 y 3 (toggle y)
        ⟨by decide,ok.2.2.1,fun _ _ p => (toggle_left _ _).mp p⟩)
      have e := h.moveMiddle a 2 d x y
      rw [first,known a 1 _ _ _ _ (.inr (.inl rfl)),known a 1 _ _ _ _ (.inr (.inl rfl)),
        known 1 _ _ _ _ _ (.inl rfl)] at e
      exact e.symm.trans (g.moveMiddle _ _ _ _ _)
    · exact (h.support.eq_zero ok).trans (g.support.eq_zero ok).symm
  funext a b c d x y
  fin_cases c
  · exact h.unit_eq g _ _ _ _ _ _ (.inr (.inr rfl))
  · exact known _ _ _ _ _ _ (.inr (.inr (.inl rfl)))
  · exact middle _ _ _ _ _
  change F a b 3 d x y = G a b 3 d x y
  by_cases ok : allows a b x ∧ allows x 3 d ∧ allows b 3 y ∧ allows a y d
  · apply mul_left_cancel₀ (g.scalar x 2 1 d (toggle d) 3
      ⟨last_shift x 3 d ok.2.1,(by decide : ∀ i, allows (toggle i) 1 i) _,
        fun _ p _ => (by decide : ∀ u, allows 2 1 u → u = 3) _ p⟩)
    have e := h.moveRight a b d x y
    rw [middle,known _ _ 1 _ _ _ (.inr (.inr (.inl rfl))),
      known _ _ 1 _ _ _ (.inr (.inr (.inl rfl))),
      known _ _ 1 _ _ _ (.inr (.inr (.inl rfl)))] at e
    exact e.trans (g.moveRight _ _ _ _ _).symm
  · exact (h.support.eq_zero ok).trans (g.support.eq_zero ok).symm

end Admissible
end CatLib.RankFour.AdjointSix
