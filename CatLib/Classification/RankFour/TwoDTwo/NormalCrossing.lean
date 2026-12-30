/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:55:12 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Exchanges

/-! # Interchange for the normal words -/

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

def acrossEmpty : Crossing ℂ State Unit Slot := fun _ p q => if p.2 = q.1 then 1 else 0

def acrossOut : Slot → Crossing ℂ State Slot Slot
  | none => fun _ p q => if p.1 = none ∧ p.2 = q.1 ∧ q.2 = none then 1 else 0
  | some (false,_) => M.acrossY
  | some (true,_) => fun i p q =>
      Crossing.mul AStep M.acrossA M.acrossY i (((),p.1),p.2) (q.1,(),q.2)

end Matrices
namespace Diagram
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] [A.Linear ℂ] [Y.Linear ℂ]
    (D : Diagram A Y)

omit [A.Additive] [A.Linear ℂ] [Y.Linear ℂ] in
theorem acrossEmpty : (empty A Y).Exchanges D.leftY Matrices.acrossEmpty := by
  rintro i j ⟨_,s⟩
  simp only [Matrices.acrossEmpty,Fintype.sum_prod_type,Fintype.sum_unique,ite_smul,
    one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,NatTrans.id_app,comp_id]
  exact (Frame.inclusion_unit_left D.leftY i j s).trans
    (Frame.inclusion_unit_right D.leftY i j s).symm

omit [A.Linear ℂ] [Y.Linear ℂ] in
theorem acrossBase {M : Matrices} : (D.normal (out none)).Exchanges D.leftY (Matrices.acrossOut M none)
    := by
  rintro i j ⟨_|s,t⟩
  · simp only [Matrices.acrossOut,Fintype.sum_prod_type,true_and,
      ite_smul,one_smul,zero_smul,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,NatTrans.id_app,comp_id]
    exact (Frame.inclusion_unit_left D.leftY i j t).trans
      (Frame.inclusion_unit_right D.leftY i j t).symm
  rw [Frame.absent_inclusion _ _ _ _ rfl,Limits.zero_comp]
  simp [Matrices.acrossOut]

namespace Realizes
variable {D} {M : Matrices} (R : D.Realizes M)
include R

omit [A.Linear ℂ] in
theorem acrossOut (s : Slot) : (D.normal (out s)).Exchanges D.leftY (M.acrossOut s) := by
  rcases s with _|⟨_|_,j⟩
  · exact D.acrossBase
  · exact R.acrossY
  rintro i k ⟨r,t⟩
  have d := R.acrossA.mul R.acrossY (fun i p q h => (R.valid.acrossA i p q h).2.2)
  have e := d i k (((),r),t)
  rw [Fintype.sum_prod_type] at e ⊢
  simp only [Fintype.sum_prod_type,Fintype.sum_unique] at e ⊢
  exact e

end Realizes
end Diagram
end CatLib.RankFour.TwoDTwo
