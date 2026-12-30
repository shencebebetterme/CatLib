/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:05:54 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Blocks

/-! # The two recoupling identities in scalar notation

A vacuum before a crossing forces a single visit to the vacuum.
A channel with an extra line contributes the two associator phases.
-/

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
variable (M : Matrices)

def go (a s t : Slot) : ℂ :=
  if a.isSome then M.slide s t else if s = none ∧ t = none then 1 else 0

def step (a s t r l : Slot) : ℂ :=
  if a.isSome then
    if bit a then M.phase s t * M.phase r l * M.triple s t r l else M.triple s t r l
  else if s = none ∧ r = none ∧ t = l then 1 else 0

def inside (a s t r l : Slot) : ℂ :=
  if a.isSome then M.step a s t r l else if t = none ∧ r = none ∧ s = l then 1 else 0

def turn (z s t r l : Slot) : ℂ :=
  if z.isSome then
    if bit z then ∑ u, M.step z s t u l * M.slide u r else M.triple s t r l
  else if s = none ∧ t = r ∧ l = none then 1 else 0

namespace Laws
variable {M} (h : M.Laws)
include h

theorem acrossA_out (a s t : Slot) :
    M.acrossA (out a) ((),s) (t,()) = M.go a s t := by
  rcases a with _|⟨_|_,r⟩
  · rfl
  · rfl
  exact h.pass_mixed s t

theorem pass_out (a s t : Slot) :
    M.pass (out a) ((),s) (t,()) = M.go a s t := by
  rcases a with _|⟨_|_,r⟩
  · exact h.pass_simple _ _ _
  · rfl
  exact h.pass_mixed s t

theorem acrossY_out (a s t r l : Slot) :
    M.acrossY (out a) (s,t) (r,l) = M.step a s t r l := by
  rcases a with _|⟨_|_,i⟩
  · rfl
  · rfl
  exact h.square_mixed _ _ _ _

theorem out_step (a s t r l : Slot) :
    M.square s (out a) t (r,l) = M.inside a s t r l := by
  rcases a with _|⟨_|_,i⟩
  · exact h.square_simple _ _ _ _ _
  · rfl
  exact h.square_mixed _ _ _ _

theorem reducePass (s t r w : Slot) :
    (∑ j, M.slide s j * ∑ u, M.go j t u * M.triple j u r w) =
    ∑ l, (∑ u, M.phase s t * M.phase u l * M.triple s t u l * M.slide u r) * M.go r l w := by
  have e := h.yyyA ((),s) t r (w,())
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Crossing.mul] at e
  change (∑ j, M.slide s j * ∑ u, M.acrossA (out j) ((),t) (u,()) * M.triple j u r w) =
    ∑ l, (∑ u, M.square s mixed t (u,l) * M.slide u r) * M.pass (out r) ((),l) (w,()) at e
  simp only [h.acrossA_out,h.square_mixed,h.pass_out] at e
  exact e

theorem reduceSquare (z s t r w v : Slot) :
    (∑ a, ∑ b, M.triple z s a b * ∑ u, M.step a b t u v * M.triple a u r w) =
    ∑ l, M.turn z s t r l * M.inside r z l w v := by
  have e := h.yyyy z s t r (w,v)
  rw [Fintype.sum_prod_type] at e
  change (∑ a, ∑ b, M.triple z s a b * ∑ u, M.acrossY (out a) (b,t) (u,v) *
    M.triple a u r w) =
      ∑ l, M.acrossOut z generator (s,t) (r,l) * M.square z (out r) l (w,v) at e
  simp only [h.acrossY_out] at e
  rw [e]
  refine Finset.sum_congr rfl ?_
  intro l _
  rcases z with _|⟨_|_,i⟩
  · rw [h.out_step]
    rfl
  · rw [h.out_step]
    rfl
  rw [h.out_step]
  change (∑ u, M.square s mixed t (u,l) * M.slide u r) * _ = _
  simp_rw [h.square_mixed]
  rfl

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo
