/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:41:51 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.PostcompositionFrame
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Basic.Complex.Basic

/-! # A right tensor action for the 2D2 fusion rule

Use the normal words `1, A, Y, AY`. Multiplication by `A` permutes
the words in pairs. In the square of `Y`, the unit has one slot and
each of `Y` and `AY` has two. The slot index records both the power
of `A` and the copy. All calculations take place in a category of
endofunctors with its strictly associative composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 940000

abbrev State := Bool × Bool
abbrev Copy := Bool × Bool
abbrev Slot := Option Copy

/-- The endpoint of a slot in the square. -/
def out : Slot → State
  | none => (false,false)
  | some i => (i.1,true)

def shift (g : Bool) (i : State) : State := if g then (!i.1,i.2) else i

def AStep : Transition State Unit :=
  ⟨fun i _ => (!i.1,i.2),fun _ _ => true⟩

def YStep : Transition State Slot :=
  ⟨fun i t => if i.2 then shift i.1 (out t) else (i.1,true),fun i t => i.2 || t.isNone⟩

variable {C : Type*} [Category* C] {A Y : C ⥤ C}

def word (A Y : C ⥤ C) : State → C ⥤ C
  | (false,false) => 𝟭 C
  | (true,false) => A
  | (false,true) => Y
  | (true,true) => A ⋙ Y

/-- The invertible line, its comparison with the generator, and the
five chosen inclusions in the square. No braiding is presumed. -/
structure Diagram (A Y : C ⥤ C) [Preadditive C] where
  line : 𝟭 C ≅ A ⋙ A
  pass : A ⋙ Y ≅ Y ⋙ A
  col : ∀ t : Slot, Retract (word A Y (out t)) (Y ⋙ Y)
  orthogonal : ∀ i j, i ≠ j → (col i).i ≫ (col j).r = 0
  total : ∑ i, (col i).r ≫ (col i).i = 𝟙 _

variable [Preadditive C]
namespace Diagram
variable (D : Diagram A Y)
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

/-- Left multiplication by the invertible letter in the normal basis. -/
def front : ∀ i : State, word A Y (!i.1,i.2) ≅ A ⋙ word A Y i
  | (false,false) => Iso.refl _
  | (true,false) => D.line
  | (false,true) => Iso.refl _
  | (true,true) => Functor.isoWhiskerRight D.line Y

/-- Right multiplication by the invertible letter. -/
def suffixA : ∀ i : State, word A Y (!i.1,i.2) ≅ word A Y i ⋙ A
  | (false,false) => Iso.refl _
  | (true,false) => D.line
  | (false,true) => D.pass
  | (true,true) => D.front (true,true) ≪≫ Functor.isoWhiskerLeft A D.pass

def aFrame : AStep.Frame (word A Y) (post A) where
  inc i _ := (D.suffixA i).hom
  ret i _ := (D.suffixA i).inv
  exact _ _ _ := Iso.hom_inv_id _
  orthogonal i s t n := (n (Subsingleton.elim _ _)).elim
  absent i s h := by contradiction

theorem aComplete : D.aFrame.Complete := by
  intro i
  rw [Fintype.sum_unique]
  exact Iso.inv_hom_id _

/-- A slot starting at the word `AY`. -/
def frontSlot (t : Slot) : word A Y (shift true (out t)) ≅ A ⋙ word A Y (out t) :=
  D.front (out t)

def yInc : ∀ (i : State) (s : Slot), word A Y (YStep.target i s) ⟶ word A Y i ⋙ Y
  | (false,false),none => 𝟙 _
  | (true,false),none => 𝟙 _
  | (_,false),some _ => 0
  | (false,true),s => (D.col s).i
  | (true,true),s => (D.frontSlot s).hom ≫ A ◁ₜ (D.col s).i

def yRet : ∀ (i : State) (s : Slot), word A Y i ⋙ Y ⟶ word A Y (YStep.target i s)
  | (false,false),none => 𝟙 _
  | (true,false),none => 𝟙 _
  | (_,false),some _ => 0
  | (false,true),s => (D.col s).r
  | (true,true),s => A ◁ₜ (D.col s).r ≫ (D.frontSlot s).inv

def yFrame : YStep.Frame (word A Y) (post Y) where
  inc := D.yInc
  ret := D.yRet
  exact i s h := by
    rcases i with ⟨_|_,_|_⟩
    · cases s <;> first | exact id_comp _ | contradiction
    · exact (D.col s).retract
    · cases s <;> first | exact id_comp _ | contradiction
    · change ((D.frontSlot s).hom ≫ A ◁ₜ (D.col s).i) ≫
        (A ◁ₜ (D.col s).r ≫ (D.frontSlot s).inv) = _
      rw [assoc,← assoc (A ◁ₜ _),← Functor.whiskerLeft_comp,(D.col s).retract]
      simp [YStep]
  orthogonal i s t n := by
    rcases i with ⟨_|_,_|_⟩
    · cases s <;> cases t <;> first | exact (n rfl).elim | exact Limits.zero_comp | exact Limits.comp_zero
    · exact D.orthogonal s t n
    · cases s <;> cases t <;> first | exact (n rfl).elim | exact Limits.zero_comp | exact Limits.comp_zero
    · change ((D.frontSlot s).hom ≫ A ◁ₜ (D.col s).i) ≫
        (A ◁ₜ (D.col t).r ≫ (D.frontSlot t).inv) = _
      rw [assoc,← assoc (A ◁ₜ _),← Functor.whiskerLeft_comp,D.orthogonal s t n,
        Functor.whiskerLeft_zero,Limits.zero_comp,Limits.comp_zero]
  absent i s h := by
    rcases i with ⟨_|_,_|_⟩ <;> cases s <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem yComplete : D.yFrame.Complete := by
  rintro ⟨_|_,_|_⟩
  · simp [Fintype.sum_option,yFrame,yInc,yRet]
  · exact D.total
  · simp [Fintype.sum_option,yFrame,yInc,yRet]
  change ∑ s, (A ◁ₜ (D.col s).r ≫ (D.frontSlot s).inv) ≫
    ((D.frontSlot s).hom ≫ A ◁ₜ (D.col s).i) = _
  simp only [assoc,Iso.inv_hom_id_assoc,← Functor.whiskerLeft_comp,← sum_left,D.total]
  rfl

end Diagram
end CatLib.RankFour.TwoDTwo
