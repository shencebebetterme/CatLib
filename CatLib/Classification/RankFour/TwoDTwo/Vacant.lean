/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:46:46 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Channels

/-! # Empty channels and signs in the channel pentagon -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open scoped Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {M : Matrices} {t : ℂ}


def mark (M : Matrices) (a : Copy) (b c : Slot) : ℂ :=
  if a.1 then M.phase b c else 1

def act (M : Matrices) (a b : Copy) : ℂ :=
  if a.1 then M.χ b else 1

theorem step_mark (M : Matrices) (a : Copy) (b c d e : Slot) :
    M.step (some a) b c d e = M.mark a b c * M.mark a d e * M.triple b c d e := by
  obtain ⟨_|_,_⟩ := a <;> simp [step,bit,mark]

theorem inside_step (M : Matrices) (a : Copy) (b c d e : Slot) :
    M.inside (some a) b c d e = M.step (some a) b c d e := rfl

theorem step_none (M : Matrices) (a b c d : Slot) :
    M.step none a b c d = if a = none ∧ c = none ∧ b = d then 1 else 0 := rfl

theorem inside_none (M : Matrices) (a b c d : Slot) :
    M.inside none a b c d = if b = none ∧ c = none ∧ a = d then 1 else 0 := rfl

theorem turn_none (M : Matrices) (a b c d : Slot) :
    M.turn none a b c d = if a = none ∧ b = c ∧ d = none then 1 else 0 := rfl

theorem mark_left (M : Matrices) (a : Copy) (s : Slot) : M.mark a none s = 1 := by
  simp [mark]

theorem mark_right (M : Matrices) (a : Copy) (s : Slot) : M.mark a s none = 1 := by
  simp [mark]

theorem vacuum (M : Matrices) : M.triple none none none none = M.C := rfl

theorem full (M : Matrices) (i j r k : Copy) :
    M.triple (some i) (some j) (some r) (some k) = M.F r k i j := rfl

namespace Laws
variable (h : M.Laws)
include h

theorem invalid_left (a : Copy) (b c : Slot) : M.triple none (some a) b c = 0 := by
  by_contra n
  exact (show ∀ a b c, ¬ linked none (some a) b c by decide +kernel)
    a b c (h.triple_support _ _ _ _ n)

theorem invalid_right (a b : Slot) (c : Copy) : M.triple a b none (some c) = 0 := by
  by_contra n
  exact h.linked_left n

theorem invalid_in (a : Copy) (b : Slot) (c : Copy) :
    M.triple (some a) none b (some c) = 0 := by
  by_contra n
  exact Option.some_ne_none _ (h.linked_in (i := a.2) (g := a.1) n).2

theorem invalid_out (a b c : Copy) : M.triple (some a) (some b) (some c) none = 0 := by
  by_contra n
  exact Option.some_ne_none _ (h.linked_out (i := c.2) (g := c.1) n).2

theorem invalid_row (a : Copy) : M.triple (some a) none none none = 0 := by
  by_contra n
  exact (show true ≠ false by decide) (congrArg Prod.snd (h.linked_row n))

theorem invalid_column (a : Copy) : M.triple none none (some a) none = 0 :=
  h.vacuum_column (some a)

end Laws

namespace Normal
variable (s : M.Normal t)
include s

theorem turn_some (i : Copy) (a b : Slot) (j : Copy) (c : Slot) :
    M.turn (some i) a b (some j) c = M.act i j * M.step (some i) a b (some j) c := by
  obtain ⟨_|_,k⟩ := i
  · simp [turn,act,step,bit]
  simp only [turn,bit,Option.isSome_some,act,ite_true,Fintype.sum_option,
    s.laws.slide_none_left,s.slide_eq,Option.some_ne_none,ite_false,mul_zero,mul_ite,
    Finset.sum_ite_eq',Finset.mem_univ,zero_add]
  rw [mul_comm]

theorem turn_zero (i : Copy) (a b c : Slot) :
    M.turn (some i) a b none c = M.e i.1 * M.step (some i) a b none c := by
  obtain ⟨_|_,k⟩ := i
  · simp [turn,e,step,bit]
  simp only [turn,bit,Option.isSome_some,e,ite_true,Fintype.sum_option,
    s.laws.slide_none_right,Option.some_ne_none,ite_false,mul_zero,
    Finset.sum_const_zero,add_zero]
  rw [mul_comm]

end Normal
end CatLib.RankFour.TwoDTwo.Matrices
