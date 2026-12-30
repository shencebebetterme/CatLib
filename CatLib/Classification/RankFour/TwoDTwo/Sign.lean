/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:02:54 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Initial

/-! # Transport to the other three normal words -/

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

def slide (s t : Slot) := M.pass generator ((),s) (t,())
def triple (z s t u : Slot) := M.square z generator s (t,u)
def phase (s t : Slot) : ℂ := if bit s && bit t then M.sign else 1

namespace Laws
variable {M} (h : M.Laws)
include h

theorem sign_mul : M.sign * M.sign = 1 := by
  have e := h.unitEq lineState
  change M.sign * (M.sign * 1) = M.unit base () ((),()) at e
  rwa [mul_one,h.unit₀] at e

theorem phase_mul (s t : Slot) : M.phase s t * M.phase s t = 1 := by
  unfold phase
  split
  · exact h.sign_mul
  exact one_mul _

theorem unit_value (i : State) : M.unit i () ((),()) = M.onA i () := by
  rcases i with ⟨_|_,_|_⟩
  · exact h.unit₀
  · exact h.unitY
  · rfl
  have e := h.unitEq generator
  change M.unit generator () ((),()) * (1 * M.sign) = M.unit mixed () ((),()) at e
  rw [h.unitY,one_mul,one_mul] at e
  exact e.symm

theorem pass_simple (g : Bool) (s t : Slot) :
    M.pass (g,false) ((),s) (t,()) = if s = none ∧ t = none then 1 else 0 := by
  split
  · rename_i e
    obtain ⟨rfl,rfl⟩ := e
    cases g
    · exact h.pass₀
    have e := h.passEq base none none rfl
    change M.pass base ((),none) (none,()) * (1 * 1) = (1*1) * _ at e
    rw [h.pass₀,one_mul,one_mul,one_mul] at e
    exact e.symm
  rename_i n
  by_contra u
  obtain ⟨a,b,_⟩ := h.toAdmissible.pass _ _ _ u
  apply n
  cases g <;> simpa [Transition.mul,AStep,YStep] using And.intro a b

theorem slide_support (s t : Slot) (n : M.slide s t ≠ 0) : out s = out t := by
  have h₁ := (h.toAdmissible.pass generator ((),s) (t,()) n).2.2
  change ((! (out s).1),(out s).2) = ((! (out t).1),(out t).2) at h₁
  have r := congrArg (fun i : State => (!i.1,i.2)) h₁
  simpa using r

theorem pass_mixed (s t : Slot) : M.pass mixed ((),s) (t,()) = M.slide s t := by
  have e := h.passEq generator s t rfl
  have q : ∀ u, M.onA (YStep.target generator u) () =
      if bit u then M.sign else 1 := by
    rintro (_|⟨_|_,z⟩) <;> rfl
  simp only [along,q] at e
  change M.slide s t * (1 * (if bit t then M.sign else 1)) =
    (1 * (if bit s then M.sign else 1)) * M.pass mixed ((),s) (t,()) at e
  simp only [one_mul] at e
  have v : (if bit s then M.sign else 1) * (if bit s then M.sign else 1) = 1 := by
    split
    · exact h.sign_mul
    exact one_mul _
  have w : M.slide s t * (if bit s then M.sign else 1) =
      M.slide s t * (if bit t then M.sign else 1) := by
    by_cases u : M.slide s t = 0
    · rw [u,zero_mul,zero_mul]
    have r : bit s = bit t := by
      have r := congrArg Prod.fst (h.slide_support s t u)
      cases s <;> cases t <;> exact r
    rw [r]
  rw [← w,mul_comm] at e
  exact mul_left_cancel₀ (left_ne_zero_of_mul (v ▸ one_ne_zero)) e.symm

end Laws
end Matrices
end CatLib.RankFour.TwoDTwo
