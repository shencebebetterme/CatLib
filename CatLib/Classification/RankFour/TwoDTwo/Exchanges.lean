/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:54:05 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Across

/-! # The two generator interchanges in a 2D2 presentation -/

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

omit [A.Linear ℂ] [Y.Linear ℂ] [Linear ℂ C] [A.Additive] in
theorem crossY (h : D.Balanced) (g : Bool) (j : State) (s t : Slot) :
    (D.yFrame.mul D.leftY).inclusion (g,true) j (s,t) =
      ((D.normal (out s)).inclusion (g,true) j t ≫
        (lift (D.col s).i).app (word A Y (g,true))) ≫ D.mover g ▷ₜ Y := by
  rw [Frame.inclusion_mul]
  cases g
  · exact D.plain (out s) (D.col s).i j t
  exact D.wrapped h (out s) (D.col s).i j t

omit [A.Linear ℂ] [Y.Linear ℂ] [Linear ℂ C] [A.Additive] in
theorem crossA (h : D.Balanced) (g : Bool) (j : State) (t : Slot) :
    (D.aFrame.mul D.leftY).inclusion (g,true) j ((),t) =
      (D.ay.inclusion (g,true) j ((),t) ≫
        (lift D.pass.hom).app (word A Y (g,true))) ≫ D.mover g ▷ₜ A := by
  rw [Frame.inclusion_mul]
  cases g
  · exact D.plain mixed D.pass.hom j t
  exact D.wrapped h mixed D.pass.hom j t

namespace Realizes
variable {D} {M : Matrices} (R : D.Realizes M)
include R
omit [A.Linear ℂ] [Y.Linear ℂ]

theorem acrossY : D.yFrame.Exchanges D.leftY M.acrossY := by
  apply Frame.represents_of_target (fun i s t n => (R.valid.acrossY i s t n).2.2)
  rintro ⟨g,_|_⟩ ⟨s,t⟩
  · rw [NatTrans.id_app,comp_id]
    cases s
    · simp only [Matrices.acrossY,Bool.false_eq_true,ite_false,Fintype.sum_prod_type,
        true_and,ite_smul,zero_smul,one_smul,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,
        Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      cases g
      · erw [Frame.inclusion_self]
        change _ ≫ Y ◁ₜ (𝟙 _) = _ ≫ (𝟙 _) ▷ₜ Y
        simp
        rfl
      refine Eq.trans ?_ ((D.leftY.mul D.yFrame).inclusion_self (true,false) (none,t)).symm
      change D.leftY.inc mixed t ≫ Y ◁ₜ (𝟙 _) = D.leftY.inc mixed t
      simp
    rename_i v
    rw [((D.yFrame.mul D.leftY).absent _ _ rfl).1]
    simp [Matrices.acrossY]
  rw [NatTrans.id_app,comp_id,← Frame.inclusion_self,D.crossY R.balanced,
    R.square s _ _ t,Preadditive.sum_comp]
  refine Finset.sum_congr rfl ?_
  rintro ⟨r,l⟩ _
  rw [Linear.smul_comp,D.after_left]
  rfl

theorem acrossA : D.aFrame.Exchanges D.leftY M.acrossA := by
  apply Frame.represents_of_target (fun i s t n => (R.valid.acrossA i s t n).2.2)
  rintro ⟨g,_|_⟩ ⟨_,t⟩
  · rw [NatTrans.id_app,comp_id]
    cases t
    · simp [Matrices.acrossA,Fintype.sum_prod_type]
      cases g
      · erw [Frame.inclusion_self]
        change D.pass.hom ≫ Y ◁ₜ (𝟙 _) = D.pass.hom ≫ (𝟙 _) ▷ₜ A
        simp
      erw [Frame.inclusion_self]
      change 𝟙 _ ≫ Y ◁ₜ D.line.hom = (D.suffixA mixed).hom ≫ D.pass.hom ▷ₜ A
      rw [id_comp]
      exact R.balanced.trans (assoc _ _ _).symm
    rename_i v
    cases g <;> rw [((D.aFrame.mul D.leftY).absent _ _ rfl).1] <;> simp [Matrices.acrossA]
  rw [NatTrans.id_app,comp_id,← Frame.inclusion_self,D.crossA R.balanced,
    R.pass _ _ ((),t),Preadditive.sum_comp]
  refine Finset.sum_congr rfl ?_
  rintro ⟨r,_⟩ _
  rw [Linear.smul_comp,D.after_left]
  rfl

end Realizes
end Diagram
end CatLib.RankFour.TwoDTwo
