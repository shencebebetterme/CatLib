/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:58:15 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Coordinates
public import CatLib.CategoryTheory.Linear.TransitionScalar

/-! # Crossing with an invertible object of order two

Prefixing a normal word by the line toggles its first bit. Crossing a
slot has only one possible sign, the associator of the pointed part.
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


def bit : Slot → Bool
  | none => false
  | some i => i.1

theorem toggle_a : Commutes AStep AStep := fun _ _ => rfl

theorem toggle_y : Commutes YStep AStep := by
  rintro ⟨_|_,_|_⟩ t
  all_goals rcases t with _|⟨_|_,s⟩ <;> rfl

namespace Matrices
variable (M : Matrices)

/-- The associator coefficient on the invertible subcategory. -/
def sign : ℂ := M.unit lineState () ((),())

def onA (i : State) (_ : Unit) : ℂ := if i.1 then M.sign else 1

def onY (i : State) (s : Slot) : ℂ := if i.1 && i.2 && bit s then M.sign else 1

def onOut : Slot → State → Slot → ℂ
  | none => fun _ _ => 1
  | some (false,_) => M.onY
  | some (true,_) => fun i t => along AStep M.onA M.onY i ((),t)

end Matrices

namespace Diagram

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] [A.Linear ℂ] [Y.Linear ℂ]
    (D : Diagram A Y)

/-- A left line has a single slot at each label. -/
def leftA : Frame (word A Y) (pre A) AStep where
  inc i _ := (D.front i).hom
  ret i _ := (D.front i).inv
  exact _ _ _ := Iso.hom_inv_id _
  orthogonal i s t n := (n (Subsingleton.elim _ _)).elim
  absent i s h := by contradiction

namespace Realizes
variable {D} {M : Matrices} (R : D.Realizes M)
include R
omit [A.Linear ℂ] [Y.Linear ℂ] in
theorem line_sign : A ◁ₜ D.line.hom = M.sign • (D.line.hom ▷ₜ A) := by
  have h := R.unit.on_slot lineState ()
  simp only [Fintype.sum_prod_type,Fintype.sum_unique] at h
  change 𝟙 A ≫ A ◁ₜ D.line.hom = M.sign • D.aa.inclusion lineState lineState ((),()) at h
  rw [id_comp,show D.aa.inclusion lineState lineState ((),()) = D.aa.inc lineState ((),())
    from Frame.inclusion_self _ _ _] at h
  change _ = M.sign • (𝟙 _ ≫ D.line.hom ▷ₜ A) at h
  rwa [id_comp] at h

omit [A.Linear ℂ] in
theorem line_cross : D.aFrame.Exchanges D.leftA (diagonal M.onA) := by
  apply Frame.diagonal_of_slots toggle_a
  rintro ⟨a,b⟩ _
  rw [show (D.leftA.mul D.aFrame).inclusion (a,b)
      ((AStep.mul AStep).target (a,b) ((),())) ((),()) = (D.leftA.mul D.aFrame).inc (a,b) ((),())
    from Frame.inclusion_self _ _ _]
  cases a <;> cases b
  · change D.line.hom ≫ A ◁ₜ (𝟙 _) = (1 : ℂ) • (D.line.hom ≫ (𝟙 _) ▷ₜ A)
    simp
  · change D.line.hom ▷ₜ Y ≫ A ◁ₜ D.pass.hom =
      (1 : ℂ) • ((D.line.hom ▷ₜ Y ≫ A ◁ₜ D.pass.hom) ≫ (𝟙 (A ⋙ Y)) ▷ₜ A)
    simp
    erw [comp_id]
  · change 𝟙 _ ≫ A ◁ₜ D.line.hom = M.sign • (𝟙 _ ≫ D.line.hom ▷ₜ A)
    simpa using R.line_sign
  change 𝟙 _ ≫ A ◁ₜ (D.line.hom ▷ₜ Y ≫ A ◁ₜ D.pass.hom) =
    M.sign • (D.pass.hom ≫ (D.line.hom ▷ₜ Y) ▷ₜ A)
  rw [id_comp,Functor.whiskerLeft_comp]
  have e : A ◁ₜ (D.line.hom ▷ₜ Y) = M.sign • ((D.line.hom ▷ₜ A) ▷ₜ Y) := by
    change (A ◁ₜ D.line.hom) ▷ₜ Y = _
    rw [R.line_sign,Functor.whiskerRight_smul]
  rw [e,Linear.smul_comp]
  congr 1
  ext T
  exact D.pass.hom.naturality (D.line.hom.app T)

end Realizes
end Diagram
end CatLib.RankFour.TwoDTwo
