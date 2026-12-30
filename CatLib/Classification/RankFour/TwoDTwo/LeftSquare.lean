/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:59:20 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.LeftLine

/-! # Scalar transport across the multiplicity spaces -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
attribute [local instance] Transition.post_linear Transition.pre_linear
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

namespace Diagram
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] [A.Linear ℂ] [Y.Linear ℂ]
    (D : Diagram A Y)

namespace Realizes
variable {D} {M : Matrices} (R : D.Realizes M)
include R

omit [A.Linear ℂ] in
theorem square_cross : D.yFrame.Exchanges D.leftA (diagonal M.onY) := by
  apply Frame.diagonal_of_slots toggle_y
  intro i s
  rcases i with ⟨_|_,_|_⟩
  · erw [Frame.inclusion_self]
    cases s
    · change 𝟙 _ ≫ A ◁ₜ (𝟙 _) = (1 : ℂ) • (𝟙 _ ≫ (𝟙 _) ▷ₜ Y)
      simp
    change 𝟙 _ ≫ A ◁ₜ 0 = (1 : ℂ) • (0 ≫ (𝟙 _) ▷ₜ Y)
    simp [Functor.whiskerLeft_zero]
  · refine Eq.trans ?_ (congrArg (M.onY (false,true) s • ·) ((D.leftA.mul D.yFrame).inclusion_self (false,true) ((),s)).symm)
    change (D.frontSlot s).hom ≫ A ◁ₜ (D.col s).i =
      (1 : ℂ) • (((D.frontSlot s).hom ≫ A ◁ₜ (D.col s).i) ≫ (𝟙 (A ⋙ Y)) ▷ₜ Y)
    simp
    erw [comp_id]
  · erw [Frame.inclusion_self]
    cases s
    · change D.line.hom ▷ₜ Y ≫ A ◁ₜ (𝟙 (A ⋙ Y)) = (1 : ℂ) • (𝟙 _ ≫ D.line.hom ▷ₜ Y)
      simp
      exact comp_id _
    change D.line.hom ▷ₜ Y ≫ A ◁ₜ (0 : A ⋙ Y ⟶ A ⋙ Y) = (1 : ℂ) • (0 ≫ D.line.hom ▷ₜ Y)
    simp [Functor.whiskerLeft_zero]
  have h : ∀ t, (D.line.hom ▷ₜ word A Y (out t)) ≫ A ◁ₜ A ◁ₜ (D.col t).i =
      (D.col t).i ≫ (D.line.hom ▷ₜ Y) ▷ₜ Y := by
    intro t
    ext T
    exact (D.col t).i.naturality (D.line.hom.app T)
  rcases s with _|⟨_|_,r⟩
  · refine Eq.trans ?_ (congrArg (M.onY (true,true) none • ·) ((D.leftA.mul D.yFrame).inclusion_self (true,true) ((),none)).symm)
    change D.line.hom ≫ A ◁ₜ (𝟙 _ ≫ A ◁ₜ (D.col none).i) =
      (1 : ℂ) • ((D.col none).i ≫ (D.line.hom ▷ₜ Y) ▷ₜ Y)
    rw [id_comp,one_smul]
    exact h none
  · refine Eq.trans ?_ (congrArg (M.onY (true,true) (some (false,r)) • ·) ((D.leftA.mul D.yFrame).inclusion_self (true,true) ((),(some (false,r)))).symm)
    let z : Slot := some (false,r)
    change D.line.hom ▷ₜ Y ≫ A ◁ₜ (𝟙 _ ≫ A ◁ₜ (D.col z).i) =
      (1 : ℂ) • ((D.col z).i ≫ (D.line.hom ▷ₜ Y) ▷ₜ Y)
    rw [id_comp,one_smul]
    exact h z
  refine Eq.trans ?_ (congrArg (M.onY (true,true) (some (true,r)) • ·) ((D.leftA.mul D.yFrame).inclusion_self (true,true) ((),(some (true,r)))).symm)
  let z : Slot := some (true,r)
  change 𝟙 _ ≫ A ◁ₜ (D.line.hom ▷ₜ Y ≫ A ◁ₜ (D.col z).i) =
    M.sign • ((D.col z).i ≫ (D.line.hom ▷ₜ Y) ▷ₜ Y)
  rw [id_comp,Functor.whiskerLeft_comp]
  change (A ◁ₜ D.line.hom) ▷ₜ Y ≫ _ = _
  rw [R.line_sign,Functor.whiskerRight_smul,Linear.smul_comp]
  exact congrArg (M.sign • ·) (h z)


end Realizes
end Diagram
end CatLib.RankFour.TwoDTwo
