/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:03:47 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Sign

/-! # The component on the generator determines every coefficient -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
attribute [local instance] Transition.post_linear Transition.pre_linear
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight


namespace Matrices.Laws
variable {M : Matrices} (h : M.Laws)
include h

theorem square_simple (g : Bool) (z s t u : Slot) :
    M.square z (g,false) s (t,u) =
      if s = none ∧ t = none ∧ z = u then 1 else 0 := by
  have p : M.square z base s (t,u) = if s = none ∧ t = none ∧ z = u then 1 else 0 := by
    cases s
    · simpa [eq_comm (a := t)] using h.square₀ z (t,u)
    rename_i r
    simp only [Option.some_ne_none,false_and,ite_false]
    by_contra n
    have d := (h.square z _ _ _ n).1
    rcases z with _|⟨_|_,v⟩ <;> contradiction
  cases g
  · exact p
  by_cases v : (YStep.mul YStep).valid lineState (t,u) = true
  · have a := h.squareEq base z s (t,u) v
    have b : M.onOut z base s = 1 := by
      rcases z with _|⟨_|_,x⟩
      · rfl
      · rfl
      exact one_mul _
    change M.square z base s (t,u) * (1 * 1) = M.onOut z base s * M.square z lineState s (t,u) at a
    rw [b,one_mul,one_mul,mul_one] at a
    exact a.symm.trans p
  rw [← p]
  have q : ∀ g : Bool, M.square z (g,false) s (t,u) = 0 := by
    intro g
    by_contra n
    have d := (h.square z _ _ _ n).2.1
    cases g <;> exact v d
  exact (q _).trans (q _).symm

theorem square_mixed (z s t u : Slot) :
    M.square z mixed s (t,u) = M.phase z s * M.phase t u * M.triple z s t u := by
  by_cases v : (YStep.mul YStep).valid mixed (t,u) = true
  · have e := h.squareEq generator z s (t,u) v
    have a : M.onOut z generator s = M.phase z s := by
      rcases z with _|⟨_|_,x⟩
      · rfl
      · rfl
      exact one_mul _
    have b : M.onY (YStep.target generator t) u = M.phase t u := by
      rcases t with _|⟨_|_,x⟩ <;> rfl
    change M.triple z s t u * (1 * M.onY (YStep.target generator t) u) =
      _ * M.square z mixed s (t,u) at e
    rw [a,b,one_mul] at e
    rw [mul_assoc,← mul_comm (M.triple z s t u),e,← mul_assoc,h.phase_mul,one_mul]
  have q : M.triple z s t u = 0 := by
    by_contra n
    have d := (h.square z generator s (t,u) n).2.1
    apply v
    cases t <;> exact d
  have p : M.square z mixed s (t,u) = 0 := by
    by_contra n
    exact v (h.square z _ _ _ n).2.1
  rw [q,p,mul_zero]

theorem determined {N : Matrices} (k : N.Laws) (a : M.sign = N.sign) (b : M.slide = N.slide)
    (c : M.triple = N.triple) : M = N := by
  have e : M.unit = N.unit := by
    funext i _ _
    simp only [h.unit_value,k.unit_value,onA,a]
  have f : M.pass = N.pass := by
    funext i s t
    rcases i with ⟨g,_|_⟩
    · rw [h.pass_simple,k.pass_simple]
    cases g
    · exact congrFun (congrFun b s.2) t.1
    exact (h.pass_mixed _ _).trans ((congrFun (congrFun b s.2) t.1).trans (k.pass_mixed _ _).symm)
  have g : M.square = N.square := by
    funext z i s t
    rcases i with ⟨j,_|_⟩
    · rw [h.square_simple,k.square_simple]
    cases j
    · exact congrFun (congrFun (congrFun (congrFun c z) s) t.1) t.2
    change M.square z mixed s (t.1,t.2) = N.square z mixed s (t.1,t.2)
    rw [h.square_mixed,k.square_mixed,c]
    simp only [phase,a]
  cases M
  cases N
  congr

end Matrices.Laws
end CatLib.RankFour.TwoDTwo
