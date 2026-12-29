/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:33:18 +08:00
-/
module

public import CatLib.Models.IzumiXu.Category
public import CatLib.FusionCategory.FusionMultiplicity.RelabelAction
public import CatLib.GroupTheory.CyclicTwo

/-! # Inversion symmetry of the multiplicity-six near-group category

On invertible lines the involution acts by inversion. On the six
three-generator vertices it exchanges the two copies and inverts the
character. Integral coordinates suffice to check invariance of the
recoupling coefficients on the allowed channels.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Reflection
open CategoryTheory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false

open CyclicTwo (Two)

def index (a b c : Label) (i : ℕ) : ℕ :=
  if a = 3 ∧ b = 3 ∧ c = 3 then (3-i%3)%3 + 3*(1-i/3) else i

def slot (a b c : Label) (i : Fin 6) : Fin 6 :=
  ⟨index a b c i,by unfold index; split <;> omega⟩

theorem involutive_slot : ∀ a b c, Function.Involutive (slot a b c) := by
  unfold Function.Involutive
  decide +kernel

def reflect : (rules .six).Relabel (rules .six) where
  equiv := involutive.toPerm
  unit := rfl
  slots a b c := (involutive_slot a b c).toPerm
  allows := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
theorem matrix : ∀ (a b c d x y : Label)
    (i : Fin (rule .six a b x)) (j : Fin (rule .six x c d))
    (k : Fin (rule .six b c y)) (l : Fin (rule .six a y d)),
    numerator .six (dual a) (dual b) (dual c) (dual d) (dual x)
      (index a b x i) (index x c d j) (dual y) (index b c y k) (index a y d l) =
    numerator .six a b c d x i j y k l := by
  decide +kernel


theorem preserves : reflect.Preserves (recoupling .six) (recoupling .six) := by
  intro a b c d p q
  change (channels .six).supported (F .six) (reflect.equiv a) (reflect.equiv b)
    (reflect.equiv c) (reflect.equiv d) (reflect.leftPath a b c d p)
    (reflect.rightPath a b c d q) = (channels .six).supported (F .six) a b c d p q
  unfold F
  rw [(evaluation .six).forward,(evaluation .six).forward]
  unfold VariableSlots.supported
  rw [reflect.leftPath_valid,reflect.rightPath_valid]
  split
  · rename_i h
    obtain ⟨x,i,j⟩ := p
    obtain ⟨y,k,l⟩ := q
    have h' : (i.val < rule .six a b x ∧ j.val < rule .six x c d) ∧
        (k.val < rule .six b c y ∧ l.val < rule .six a y d) := by
      simpa only [Rules.leftValid,Rules.rightValid,VariableSlots.rules,Bool.and_eq_true,
        decide_eq_true_eq] using! h
    exact congrArg (fun z => Coeff.value .six z / 72)
      (matrix a b c d x y ⟨i,h'.1.1⟩ ⟨j,h'.1.2⟩ ⟨k,h'.2.1⟩ ⟨l,h'.2.2⟩)
  · rfl

theorem square : reflect.trans reflect = Rules.Relabel.refl _ := by
  apply Rules.Relabel.ext
  · exact Equiv.ext involutive
  · funext a b c
    apply Equiv.ext
    intro i
    revert a b c i
    decide +kernel

/-- The identity element fixes every trivalent basis vector. -/
def vertexAction (g : Two) : (rules .six).Relabel (rules .six) :=
  if g = 1 then Rules.Relabel.refl _ else reflect

def symmetry : Rules.Symmetry (recoupling .six) Two where
  relabel := vertexAction
  preserves g := by
    unfold vertexAction
    split
    · intro a b c d p q; rfl
    · exact preserves
  one := rfl
  mul g h := by
    rcases CyclicTwo.cases g with rfl | rfl <;> rcases CyclicTwo.cases h with rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact square.symm

scoped instance action : CategoricalGroupAction Two (Category .six) := symmetry.action

scoped instance tensorAction : TensorGroupAction ℂ Two (Category .six) := symmetry.tensorAction

abbrev Fixed := EquivariantObject Two (Category .six)

end CatLib.IzumiXu.Reflection
