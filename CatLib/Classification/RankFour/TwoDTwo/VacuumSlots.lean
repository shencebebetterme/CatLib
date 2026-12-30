/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:06:40 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Overlap

/-! # Support of the vacuum rows and columns -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
attribute [local instance] Transition.post_linear Transition.pre_linear
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

namespace Matrices

/-- Matched endpoints of a three-letter path. -/
abbrev linked (z s t u : Slot) :=
  (normalStep (out z)).valid generator s = true ∧
    (YStep.mul YStep).valid generator (t,u) = true ∧
    (normalStep (out z)).target generator s = (YStep.mul YStep).target generator (t,u)

namespace Laws
variable {M : Matrices} (h : M.Laws)
include h

theorem linked_col {a b : Slot} (n : M.triple none none a b ≠ 0) : out a = out b := by
  exact (show ∀ a b, linked none none a b → out a = out b by decide +kernel) a b
    (h.triple_support _ _ _ _ n)

theorem linked_row {a b : Slot} (n : M.triple a b none none ≠ 0) : out a = out b := by
  exact (show ∀ a b, linked a b none none → out a = out b by decide +kernel) a b
    (h.triple_support _ _ _ _ n)

theorem linked_in {g i : Bool} {a b : Slot} (n : M.triple (branch g i) none a b ≠ 0) :
    out a = (g,true) ∧ b = none := by
  exact (show ∀ g i a b, linked (branch g i) none a b → out a = (g,true) ∧ b = none
    by decide +kernel) g i a b (h.triple_support _ _ _ _ n)

theorem linked_out {g i : Bool} {a b : Slot} (n : M.triple a b (branch g i) none ≠ 0) :
    out a = (g,true) ∧ b = none := by
  exact (show ∀ g i a b, linked a b (branch g i) none → out a = (g,true) ∧ b = none
    by decide +kernel) g i a b (h.triple_support _ _ _ _ n)

theorem linked_left {a b : Slot} {g i : Bool} (n : M.triple a b none (branch g i) ≠ 0) :
    False := by
  exact (show ∀ a b g i, ¬ linked a b none (branch g i) by decide +kernel)
    a b g i (h.triple_support _ _ _ _ n)

theorem slide_none (s : Slot) :
    M.slide none s = (if s = none then M.η else 0) ∧
    M.slide s none = (if s = none then M.η else 0) := by
  cases s
  · exact ⟨rfl,rfl⟩
  rename_i i
  simp only [Option.some_ne_none,ite_false]
  constructor
  · by_contra n
    exact (show false ≠ true by decide) (congrArg Prod.snd (h.slide_support _ _ n))
  by_contra n
  exact (show true ≠ false by decide) (congrArg Prod.snd (h.slide_support _ _ n))

theorem slide_none_left (s : Slot) : M.slide none s = if s = none then M.η else 0 :=
  (h.slide_none s).1

theorem slide_none_right (s : Slot) : M.slide s none = if s = none then M.η else 0 :=
  (h.slide_none s).2

theorem vacuum_element (s : Slot) :
    M.triple none none none s = if s = none then M.C else 0 := by
  cases s
  · rfl
  rename_i r
  simp only [Option.some_ne_none,ite_false]
  by_contra n
  exact h.linked_left (i := r.2) (g := r.1) n

theorem vacuum_column (s : Slot) :
    M.triple none none s none = if s = none then M.C else 0 := by
  cases s
  · rfl
  simp only [Option.some_ne_none,ite_false]
  by_contra n
  exact (show true ≠ false by decide) (congrArg Prod.snd (h.linked_col n))

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo
