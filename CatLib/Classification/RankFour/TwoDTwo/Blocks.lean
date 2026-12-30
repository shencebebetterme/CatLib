/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:04:51 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Translate
public import Mathlib.Data.Matrix.Basic

/-! # The two two-dimensional multiplicity spaces

The slide and the rotation are block diagonal. The two matrices involving
the vacuum path encode the corresponding pairings. Rows are target
indices and columns are source indices for the slide and rotation.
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


/-- The two channels in a fixed multiplicity space. -/
def branch (g i : Bool) : Slot := some (g,i)

abbrev Block := Matrix Bool Bool ℂ

theorem sum_block (f : Slot → ℂ) (g : Bool)
    (h : ∀ s, f s ≠ 0 → out s = (g,true)) :
    ∑ s, f s = ∑ i, f (branch g i) := by
  have a : f none = 0 := by
    by_contra n
    cases h none n
  rw [Fintype.sum_option,a,zero_add,Fintype.sum_prod_type,Finset.sum_eq_single g]
  · rfl
  · intro g' _ n
    apply Finset.sum_eq_zero
    intro i _
    by_contra e
    exact n (congrArg Prod.fst (h (branch g' i) e))
  simp

theorem sum_vacuum (f : Slot → ℂ) (h : ∀ s, f s ≠ 0 → out s = base) :
    ∑ s, f s = f none := by
  rw [Finset.sum_eq_single none]
  · rintro (_|s) _ n
    · contradiction
    by_contra e
    have bad : true = false := congrArg Prod.snd (h (some s) e)
    contradiction
  simp

namespace Matrices
variable (M : Matrices)

def η := M.slide none none
def l (g : Bool) : ℂ := if g then M.sign else 1
def C := M.triple none none none none
def H (g : Bool) : Block := fun i j => M.slide (branch g j) (branch g i)
def B (g : Bool) : Block := fun i j => M.triple (branch g j) none (branch g i) none
def P (g : Bool) : Block := fun i j => M.triple none none (branch g i) (branch g j)
def Q (g : Bool) : Block := fun i j => M.triple (branch g i) (branch g j) none none

namespace Laws
variable {M} (h : M.Laws)
include h

theorem l_mul (g : Bool) : M.l g * M.l g = 1 := by
  cases g
  · exact one_mul _
  exact h.sign_mul

theorem slide_square (s t : Slot) :
    (∑ u, M.slide s u * M.slide u t) = if s = t then M.l (bit t) else 0 := by
  have a := h.yyAA () s t ((),())
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Crossing.mul,acrossEmpty,
    ite_mul,zero_mul,one_mul,h.unitY,h.unit_value] at a
  have e : M.onA (leftStep.target generator t) () = M.l (bit t) := by
    rcases t with _|⟨_|_,i⟩ <;> rfl
  rw [e] at a
  simpa only [acrossA,show (AStep.target generator ()).2 = true from rfl,
    show generator.2 = true from rfl,ite_true,h.pass_mixed,slide,
    show AStep.target generator () = mixed from rfl, show mixed.2 = true from rfl] using a

theorem eta_mul : M.η * M.η = 1 := by
  have e := h.slide_square none none
  rw [sum_vacuum _ (fun r n => (h.slide_support none r (left_ne_zero_of_mul n)).symm)] at e
  exact e

theorem slide_involution (g : Bool) : M.H g * M.H g = M.l g • (1 : Block) := by
  ext i j
  have a := h.slide_square (branch g j) (branch g i)
  rw [sum_block _ g (fun r n => (h.slide_support (branch g j) r (left_ne_zero_of_mul n)).symm)] at a
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    mul_ite,mul_one,mul_zero]
  simpa [H,branch,bit,eq_comm,mul_comm] using a

theorem triple_support (z s t u : Slot) (n : M.triple z s t u ≠ 0) :
    (normalStep (out z)).valid generator s = true ∧
      (YStep.mul YStep).valid generator (t,u) = true ∧
      (normalStep (out z)).target generator s = (YStep.mul YStep).target generator (t,u) :=
  h.square z _ _ _ n

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo
