/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:00:44 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.LeftSquare

/-! # The scalar transport equations in a normalized diagram -/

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

/-- Transport across the permutation of simple labels. -/
structure Transport (M : Matrices) : Prop where
  unitEq : ∀ i, M.unit i () ((),()) * along AStep M.onA M.onA i ((),()) =
    M.unit (AStep.target i ()) () ((),())
  passEq : ∀ i s t, (YStep.mul AStep).valid (AStep.target i ()) (t,()) = true →
    M.pass i ((),s) (t,()) * along YStep M.onY M.onA i (t,()) =
    along AStep M.onA M.onY i ((),s) * M.pass (AStep.target i ()) ((),s) (t,())
  squareEq : ∀ i z s t, (YStep.mul YStep).valid (AStep.target i ()) t = true →
    M.square z i s t * along YStep M.onY M.onY i t =
    M.onOut z i s * M.square z (AStep.target i ()) s t

end Matrices

namespace Diagram
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] [A.Linear ℂ] [Y.Linear ℂ]
    (D : Diagram A Y)

omit [A.Additive] [A.Linear ℂ] [Y.Additive] [Y.Linear ℂ] in
theorem empty_cross : (empty A Y).Exchanges D.leftA
    (diagonal (fun _ (_ : Unit) => (1 : ℂ))) := by
  rintro i j ⟨_,_⟩
  simp only [diagonal,Fintype.sum_prod_type,Fintype.sum_unique,ite_true,one_smul,
    NatTrans.id_app,comp_id]
  exact (Frame.inclusion_unit_left D.leftA i j ()).trans
    (Frame.inclusion_unit_right D.leftA i j ()).symm

namespace Realizes
variable {D} {M : Matrices} (R : D.Realizes M)
include R

omit [A.Linear ℂ] in
theorem out_cross (s : Slot) :
    (D.normal (out s)).Exchanges D.leftA (diagonal (M.onOut s)) := by
  rcases s with _|⟨_|_,v⟩
  · rintro i j ⟨t,_⟩
    simp only [diagonal,Fintype.sum_prod_type,Fintype.sum_unique,ite_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,NatTrans.id_app,comp_id,Matrices.onOut,one_smul]
    cases t
    · exact (Frame.inclusion_unit_left D.leftA i j ()).trans
        (Frame.inclusion_unit_right D.leftA i j ()).symm
    rw [Frame.absent_inclusion _ _ _ _ rfl,Frame.absent_inclusion _ _ _ _ rfl]
  · exact R.square_cross
  rintro i j ⟨t,_⟩
  have h := (R.line_cross.along R.square_cross toggle_a) i j (((),t),())
  simp only [Fintype.sum_prod_type,Fintype.sum_unique] at h ⊢
  simp only [diagonal,Prod.mk.injEq,true_and,Matrices.onOut] at h ⊢
  exact h

theorem transport : M.Transport := by
  have a := R.line_cross
  have y := R.square_cross
  refine ⟨fun i => ?_, fun i s t v => ?_, fun i z s t v => ?_⟩
  · simpa only [one_mul] using D.empty_cross.ratio (a.along a toggle_a)
      R.unit R.nz R.valid.unit i () ((),()) rfl
  · exact (a.along y toggle_a).ratio (y.along a toggle_y) R.pass R.nz R.valid.pass i
      ((),s) (t,()) (by simpa [Transition.mul,AStep] using v)
  exact (R.out_cross z).ratio (y.along y toggle_y) (R.square z) R.nz (R.valid.square z)
    i s t (by simpa [Transition.mul,AStep] using v)

end Realizes
end Diagram
end CatLib.RankFour.TwoDTwo
