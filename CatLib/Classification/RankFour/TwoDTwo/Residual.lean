/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:27:59 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.StandardValues

/-! # Residual scaling of the two multiplicity spaces

For the standard spectrum the pairing is off diagonal in both spaces.
Scaling the eigenlines by reciprocal factors preserves both pairings.
One fourth root and one square root suffice to make the two free
nonzero coefficients equal to one.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000

namespace Spectrum
open TwelfthRoot
open scoped Classical

variable {M : Matrices} {t : ℂ} {X : Spectrum}


namespace Matches

variable (u : standard.Matches M 1)
include u

theorem cell10_eq : value M 1 10 = M.F (false,false) (false,false) (true,true) (true,true) := by
  change M.F _ _ (M.mate 1 (true,false)) (M.mate 1 (true,false)) = _
  rw [← u.mate]
  rfl

theorem cell15_eq : value M 1 15 = M.F (false,false) (false,false) (true,false) (true,false) := by
  change M.F _ _ (M.mate 1 (true,true)) (M.mate 1 (true,true)) = _
  rw [← u.mate]
  rfl

theorem residual :
    ∃ x : Bool → Bool → ℂˣ, (∀ g i, x g i * x g (!i) = 1) ∧
      ((x false false).val^2 * ((x true true)⁻¹).val^2) * value M 1 10 = 1 ∧
      ((x false false).val^2 * ((x true false)⁻¹).val^2) * value M 1 15 = 1 := by
  have n : -(1 + M.C)/8 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    apply neg_ne_zero.mpr
    intro e
    have r : M.C = -1 := by linear_combination e
    have s := u.normal.vacuum
    norm_num [r] at s
  obtain ⟨a,b,h,k⟩ := reciprocal_scales (left_ne_zero_of_mul (u.cell10.symm ▸ n))
    (left_ne_zero_of_mul (u.cell15.symm ▸ n))
  let z : Bool → ℂˣ := fun g => if g then b else a
  refine ⟨fun g i => if i then (z g)⁻¹ else z g,?_,?_,k⟩
  · intro g i
    cases i <;> simp
  simpa only [z,ite_true,ite_false,Bool.false_eq_true,inv_inv] using h

theorem partner_flip (g i : Bool) : M.partner 1 g i = !i :=
  (congrArg Prod.snd (u.mate (g,i))).symm.trans (by cases i <;> rfl)

open scoped Matrix

theorem preserve (x : Bool → Bool → ℂˣ) (p : ∀ g i, x g i * x g (!i) = 1) (g : Bool) :
    (diagonalUnits (x g)).val * M.P g * (diagonalUnits (x g)).valᵀ = M.form 1 g := by
  ext i j
  rw [diagonalUnits_congr,u.normal.pairing,Matrices.form,u.partner_flip]
  split
  · next e =>
      rw [← e,mul_right_comm,← Units.val_mul,p,Units.val_one,one_mul]
  rw [mul_zero,zero_mul]

end Matches
end Spectrum
end CatLib.RankFour.TwoDTwo
