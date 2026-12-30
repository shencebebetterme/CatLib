/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:04:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransitionCoordinates
public import CatLib.CategoryTheory.Linear.PostcompositionFrame

/-! # Evaluation of right regular transition coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.Transition.Frame
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

variable {I S T : Type*} {a : Transition I S} {b : Transition I T}
    {C : Type*} [Category* C] [Preadditive C]
    {N : I → C ⥤ C} {U V : C ⥤ C}
    {P : Frame N (post U) a} {Q : Frame N (post V) b}

def evaluate (P : Frame N (post U) a) (X : C) :
    Frame (fun i => (N i).obj X) U a where
  inc i s := (P.inc i s).app X
  ret i s := (P.ret i s).app X
  exact i s v := NatTrans.congr_app (P.exact i s v) X
  orthogonal i s t n := NatTrans.congr_app (P.orthogonal i s t n) X
  absent i s v := ⟨NatTrans.congr_app (P.absent i s v).1 X,
    NatTrans.congr_app (P.absent i s v).2 X⟩

theorem Complete.evaluate [Fintype S] (p : P.Complete) (X : C) :
    (P.evaluate X).Complete := by
  intro i
  have t := NatTrans.congr_app (p i) X
  rw [NatTrans.app_sum] at t
  exact t

theorem inclusion_app [DecidableEq I] (P : Frame N (post U) a) (X : C)
    (i j : I) (s : S) :
    (P.inclusion i j s).app X = (P.evaluate X).inclusion i j s := by
  by_cases e : j = a.target i s
  · subst j
    rw [inclusion_self,inclusion_self]
    rfl
  rw [P.inclusion_zero _ _ _ e,(P.evaluate X).inclusion_zero _ _ _ e]
  rfl

/-- The same coefficient array works at every object. -/
theorem Represents.evaluate {k : Type*} [Field k] [Linear k C] [DecidableEq I]
    [Fintype T] {f : U ⟶ V} {m : Entries k I S T}
    (h : P.Represents Q (lift f) m) (X : C) :
    (P.evaluate X).Represents (Q.evaluate X) f m := by
  intro i j s
  have t := NatTrans.congr_app (h i j s) X
  simp only [NatTrans.comp_app,NatTrans.app_sum,NatTrans.app_smul,inclusion_app] at t
  exact t

end CatLib.Transition.Frame
