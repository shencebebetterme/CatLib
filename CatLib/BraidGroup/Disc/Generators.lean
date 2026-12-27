/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:23:22 +08:00
-/
module

public import CatLib.BraidGroup.Disc.Comparison

/-! # The images of the Artin generators under the disc comparison -/

@[expose] public section

open Function Equiv MulOpposite CatLib.PlaneConfiguration CatLib.ArtinBraid
open scoped unitInterval

namespace CatLib.DiscBraid

noncomputable section

variable {m : ℕ}

theorem rotPoint_unchart (i : Fin m) (s : ℝ) (j : Fin (m+1)) :
    unchart (m+1) (rotPoint (m+1) i true j s) = PlaneConfiguration.rotate i s j := by
  have hr : 0 < 2 / (((m+1 : ℕ) : ℝ) + 1) := by positivity
  have hc : ((m+1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 + 1 ≠ 0)
  rw [PlaneConfiguration.rotate, rotPoint]
  split_ifs with hj hj'
  · subst j
    rw [DiscTwist.rotate_of_le_half hr, Complex.exp_ofReal_mul_I]
    · simp only [Bool.cond_true, Fin.val_castSucc, unchart, standardCoord, standardMid, Complex.mk_eq_add_mul_I]
      push_cast at hc ⊢
      field_simp
      ring
    · rw [norm_standardCoord_sub_standardMid]
      simp only [Fin.val_castSucc, sub_self,mul_zero,zero_sub,abs_neg,abs_one]
      exact le_of_eq (by ring)
  · subst j
    rw [DiscTwist.rotate_of_le_half hr, Complex.exp_ofReal_mul_I]
    · simp only [Bool.cond_true, Fin.val_succ, unchart, standardCoord, standardMid, Complex.mk_eq_add_mul_I]
      push_cast at hc ⊢
      field_simp
      ring
    · rw [norm_standardCoord_sub_standardMid]
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      norm_num
      exact le_of_eq (by ring)
  · rw [rotate_standardCoord_of_ne (i := i.val) (j := j.val) _ (fun h => hj (Fin.ext h)) (fun h => hj' (Fin.ext h))
      hr (two_div_le_three_div _), ← chart_base j, unchart_chart]
    simp [base, Complex.mk_eq_add_mul_I]

theorem expandStrands_forget {n : ℕ} {p : Perm (Fin n)}
    (γ : Path (stdConf n 1) (stdConf n p)) (t : I) :
    (expandStrands γ).forget t = project (unchart n ∘ (γ t).val) := by
  change _ = project (inPlane (γ t)).val
  rw [project_eq (inPlane (γ t)).property]
  rfl

/-- An Artin generator maps to the counterclockwise half turn of adjacent punctures. -/
@[simp] theorem toDisc_generator (i : Fin m) :
    toDisc m (GroupOn.σ i) = QuotientGroup.mk (halfTwist (m+1) i) := by
  refine (toDisc_of_motion (rotPath (m+1) i true 1) ?_).trans (motionClass_rotPath _ _ true _)
  rw [GroupOn.reverse_σ, unop_op, artinEquiv_generator]
  congr 1
  ext1
  funext t
  rw [expandStrands_forget, PlaneConfiguration.halfTwist_apply]
  exact congrArg project (funext fun j => rotPoint_unchart i t j)

end
end CatLib.DiscBraid
