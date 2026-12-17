/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:02:38 +08:00
-/
module

public import CatLib.Modular.WZW.Verlinde
public import CatLib.Modular.WZW.ModularRelation

/-! # The WZW balancing identity

Evaluate the character product on one column of the Kac–Peterson
matrix. The modular relation at the vacuum then replaces the sum of
twisted dimensions by the corresponding entry of `ST⁻¹S`. The anomaly
cancels, giving the balancing formula for all WZW labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Weight

variable (t : DynkinType) (k : ℕ)

/-- Each column of the normalized matrix is a common eigenvector for
the multiplication operators in the character basis. -/
theorem verlinde_diagonal (a b j : Weight t k) :
    ∑ c, t.verlinde k a b c * t.normalizedS k c j * t.normalizedS k j (vacuum t k) =
      t.normalizedS k a j * t.normalizedS k j b := by
  have h := congrFun (t.verlinde_mul k a b) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    characterBasis_apply, character_alcove] at h
  rw [t.normalizedS_symmetric k j b, t.normalizedS_symmetric k j (vacuum t k)]
  refine Eq.trans ?_ ((congrArg (· * t.normalizedS k (vacuum t k) j ^ 2) h).trans ?_)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp [t.normalizedS_vacuum_ne_zero k j]
  · field_simp [t.normalizedS_vacuum_ne_zero k j]

/-- The balancing identity in the unitary normalization. -/
theorem balancing (a b : Weight t k) :
    t.normalizedS k (vacuum t k) (vacuum t k) *
      (∑ c, t.verlinde k a b c * c.twist * (c.qdim : ℂ)) =
        a.twist * t.normalizedS k a b * b.twist := by
  let v := vacuum t k
  apply mul_left_cancel₀ (t.anomaly_ne_zero k)
  calc
    _ = ∑ c, t.verlinde k a b c *
        ∑ j, t.normalizedS k c j * j.twist⁻¹ * t.normalizedS k j v := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [t.sts, t.normalizedS_symmetric k c v]
      unfold v
      rw [t.normalizedS_vacuum_qdim k c, Weight.twist_vacuum]
      ring
    _ = ∑ j, t.normalizedS k a j * j.twist⁻¹ * t.normalizedS k j b := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_right_comm (t.normalizedS k a j), ← t.verlinde_diagonal, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := t.sts k a b

end CatLib.WZW.DynkinType
