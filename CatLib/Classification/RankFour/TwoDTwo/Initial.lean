/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:02:07 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.LeftTransport
public import CatLib.Classification.RankFour.TwoDTwo.Pentagon

/-! # Initial values of the recoupling matrices -/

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

/-- Normalizations on the empty word and across the square of the line. -/
structure Initial (M : Matrices) : Prop where
  unit₀ : M.unit base () ((),()) = 1
  unitY : M.unit generator () ((),()) = 1
  pass₀ : M.pass base ((),none) (none,()) = 1
  square₀ : ∀ z t, M.square z base none t = if (none,z) = t then 1 else 0

structure Laws (M : Matrices) : Prop extends M.Initial, M.Transport, M.Coherent

end Matrices

namespace Diagram

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] [A.Linear ℂ] [Y.Linear ℂ]
    (D : Diagram A Y)

omit [A.Additive] [A.Linear ℂ] [Y.Linear ℂ] [Linear ℂ C] in
theorem square_seed (z : Slot) :
    (D.normal (out z)).inclusion base ((YStep.mul YStep).target base (none,z)) none ≫
      (lift (D.col z).i).app (word A Y base) = D.yy.inc base (none,z) := by
  have e : D.yy.inc base (none,z) = (D.col z).i := by
    change (D.col z).i ≫ (𝟙 Y) ▷ₜ Y = _
    simp
  rw [e]
  have g : (D.normal (out z)).inclusion base ((YStep.mul YStep).target base (none,z)) none =
      𝟙 (word A Y (out z)) := by
    rcases z with _|⟨_|_,r⟩
    · exact (D.normal _).inclusion_self base none
    · exact (D.normal _).inclusion_self base none
    refine Eq.trans ((D.normal _).inclusion_self base none) ?_
    change 𝟙 _ ≫ (𝟙 _) ▷ₜ Y = _
    simp
    rfl
  rw [g]
  exact id_comp _

namespace Realizes
variable {D} {M : Matrices} (R : D.Realizes M)
include R

omit [A.Linear ℂ] [Y.Linear ℂ] in
theorem initial : M.Initial := by
  constructor
  · have h := R.unit.single R.nz R.valid.unit base () ((),()) rfl rfl
    suffices d : (empty A Y).inclusion base base () ≫ (lift D.line.hom).app (word A Y base) =
        D.aa.inc base ((),()) by exact h d _
    erw [Frame.inclusion_self]
    change 𝟙 _ ≫ D.line.hom = D.line.hom ≫ (𝟙 _) ▷ₜ A
    simp
  · have h := R.unit.single R.nz R.valid.unit generator () ((),()) rfl rfl
    suffices d : (empty A Y).inclusion generator generator () ≫
        (lift D.line.hom).app (word A Y generator) = D.aa.inc generator ((),()) by exact h d _
    erw [Frame.inclusion_self]
    change 𝟙 _ ≫ Y ◁ₜ D.line.hom = (D.suffixA mixed).hom ≫ D.pass.hom ▷ₜ A
    rw [id_comp]
    exact R.balanced.trans (assoc _ _ _).symm
  · have h := R.pass.single R.nz R.valid.pass base ((),none) (none,()) rfl rfl
    suffices d : D.ay.inclusion base mixed ((),none) ≫
        (lift D.pass.hom).app (word A Y base) = D.ya.inc base (none,()) by exact h d _
    refine Eq.trans (congrArg (· ≫ _) (D.ay.inclusion_self base ((),none))) ?_
    change (𝟙 _ ≫ (𝟙 _) ▷ₜ Y) ≫ D.pass.hom = D.pass.hom ≫ (𝟙 _) ▷ₜ A
    simp
  intro z t
  refine (R.square z).single R.nz (R.valid.square z) base none (none,z) ?_ rfl (D.square_seed z) t
  rcases z with _|⟨_|_,r⟩ <;> rfl

theorem laws : M.Laws := ⟨R.initial,R.transport,R.coherent⟩

end Realizes
end Diagram
end CatLib.RankFour.TwoDTwo
