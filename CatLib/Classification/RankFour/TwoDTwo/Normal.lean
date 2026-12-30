/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:49:47 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Diagram
public import CatLib.CategoryTheory.Linear.TransitionInterchange
public import CatLib.CategoryTheory.Linear.TransitionSupport

/-! # The normal-word frames of the 2D2 right action

Slots for a normal word are indexed uniformly by the five slots of
the square. Only the vacuum position is used for a product of lines.
The same frames encode left multiplication by the generator.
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

def base : State := (false,false)
def generator : State := (false,true)
def lineState : State := (true,false)
def mixed : State := (true,true)

def silent (a : Transition State Unit) : Transition State Slot where
  target i _ := a.target i ()
  valid i t := a.valid i () && t.isNone

def skip (a : Transition State (Unit × Slot)) : Transition State Slot where
  target i s := a.target i ((),s)
  valid i s := a.valid i ((),s)

def normalStep : State → Transition State Slot
  | (false,false) => silent (Transition.trivial _)
  | (true,false) => silent AStep
  | (false,true) => YStep
  | (true,true) => skip (AStep.mul YStep)

def leftStep : Transition State Slot where
  target i s := (normalStep i).target generator s
  valid i s := (normalStep i).valid generator s

variable {C : Type*} [Category* C] [Preadditive C]
    {F : C ⥤ C} {N : State → C} {A Y : C ⥤ C}

def silence {a : Transition State Unit} (P : Frame N F a) : Frame N F (silent a) where
  inc i t := if t.isNone then P.inc i () else 0
  ret i t := if t.isNone then P.ret i () else 0
  exact i t h := by
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [ite_eq_left v,ite_eq_left v]
    exact P.exact i () u
  orthogonal i t r ne := by
    cases t <;> cases r <;> first | exact (ne rfl).elim | simp
  absent i t h := by
    cases t
    · simp [P.absent i () (by simpa [silent] using h)]
    simp

def skipFrame {a : Transition State (Unit × Slot)} (P : Frame N F a) : Frame N F (skip a) where
  inc i s := P.inc i ((),s)
  ret i s := P.ret i ((),s)
  exact i s h := P.exact i ((),s) h
  orthogonal i s t n := P.orthogonal i ((),s) ((),t) (fun e => n (congrArg Prod.snd e))
  absent i s h := P.absent i ((),s) h

namespace Diagram
variable (D : Diagram A Y) [A.Additive] [Y.Additive]

abbrev empty (A Y : C ⥤ C) : Frame (word A Y) (post (𝟭 C)) (Transition.trivial State) :=
  Frame.trivial _

abbrev aa := D.aFrame.join D.aFrame
abbrev ay := D.aFrame.join D.yFrame
abbrev ya := D.yFrame.join D.aFrame
abbrev yy := D.yFrame.join D.yFrame

def normal : ∀ i : State, Frame (word A Y) (post (word A Y i)) (normalStep i)
  | (false,false) => silence (empty A Y)
  | (true,false) => silence D.aFrame
  | (false,true) => D.yFrame
  | (true,true) => skipFrame D.ay

omit [A.Additive] in
theorem normalComplete (i : State) : (D.normal i).Complete := by
  rcases i with ⟨_|_,_|_⟩
  · intro j
    simp [normal,silence,empty,Frame.trivial,Transition.trivial,Fintype.sum_option]
    exact id_comp (𝟙 _)
  · exact D.yComplete
  · intro j
    simp [normal,silence,aFrame,Fintype.sum_option]
  intro j
  have h := (Frame.Complete.mul _ _ D.aComplete D.yComplete) j
  rw [Fintype.sum_prod_type,Fintype.sum_unique] at h
  exact h

/-- Prefixing a normal word by the generator. -/
def leftY : Frame (word A Y) (pre Y) leftStep where
  inc i t := (D.normal i).inc generator t
  ret i t := (D.normal i).ret generator t
  exact i t h := (D.normal i).exact generator t h
  orthogonal i s t h := (D.normal i).orthogonal generator s t h
  absent i t v := (D.normal i).absent generator t v

omit [A.Additive] in
theorem leftYComplete : D.leftY.Complete := fun i => D.normalComplete i generator

end Diagram

instance word_additive [A.Additive] [Y.Additive] (i : State) : (word A Y i).Additive := by
  rcases i with ⟨_|_,_|_⟩ <;> simp only [word] <;> infer_instance

instance word_linear [A.Additive] [Y.Additive] [Linear ℂ C] [A.Linear ℂ] [Y.Linear ℂ]
    (i : State) : (word A Y i).Linear ℂ := by
  rcases i with ⟨_|_,_|_⟩ <;> simp only [word] <;> infer_instance

end CatLib.RankFour.TwoDTwo
