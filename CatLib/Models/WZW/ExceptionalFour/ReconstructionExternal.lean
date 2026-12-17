/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:13:07 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.ReconstructionCauchy

/-! # Recovering the vector projection away from the returning paths

The diagonal crossing cannot be the entire row. This forces each vector
projection weight to be nonzero. The eigenvalue equation then determines
the weights by the Cauchy system.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 850000

theorem external.ne {a : Target} (ha : external a) : a ≠ 6 :=
  (show ∀ l, external l → l ≠ 6 by decide +kernel) a ha

theorem external.single {a : Target} (ha : external a) : ¬ paired a :=
  (show ∀ l, external l → ¬paired l by decide +kernel) a ha

theorem paired.ne {a : Target} (ha : paired a) : a ≠ 6 :=
  (show ∀ l, paired l → l ≠ 6 by decide +kernel) a ha

theorem paired.absent {a : Target} (ha : paired a) : ∀ i, pathTarget i ≠ a :=
  (show ∀ l, paired l → ∀ i, pathTarget i ≠ l by decide +kernel) a ha

theorem returning_active : ∀ i, active 6 i := by decide +kernel

variable {p : Target → Path → ℂ} {w r : Path → ℂ} {H : Target → Matrix Path Path ℂ}
    (A : Annulus) (T : Arithmetic p w r H)
    {a : Target} {i j : Path}

namespace Annulus

theorem sum_inverse (i : Path) (hi : active a i) :
    ∑ k, A.C a i k * A.Ci a k i = 1 := by
  simpa [Matrix.mul_apply,hi] using A.mul a i i

theorem entry (hi : active a i) (z : den a i j ≠ 0) :
    A.C a i j = (if i = j then g a i else 0) +
      f a i j * (skein e0 * A.P0 a i j + skein e1 * A.P1 a i j) := by
  have h := A.rel a i j
  rw [A.inv, ← mul_assoc, ← one_sub_mul] at h
  change den a i j * A.C a i j = _ at h
  apply mul_left_cancel₀ z
  rw [h,mul_add, f, mul_inv_cancel_left₀ z]
  by_cases ij : i = j
  · subst j
    simp [hi,g,f,mul_comm (q^2-1),mul_inv_cancel_left₀ z,add_assoc]
  · simp [ij]

include T

theorem external_entry (ha : external a) (hi : active a i) (k : Path) :
    A.C a i k = (if i = k then g a i else 0) + f a i k * (skein e1 * A.P1 a i k) := by
  by_cases hk : active a k
  · rw [A.entry hi (T.denom a i k hi hk (.inl ha.single)), A.zero0 a ha.ne]
    simp
  · have ne : i ≠ k := by rintro rfl; contradiction
    rw [A.supp a i k (.inr hk), A.supp1 a i k (.inr hk)]
    simp [ne]

theorem projection_ne (ha : external a) (hi : active a i) : A.P1 a i i ≠ 0 := by
  intro h
  apply T.off a i ha hi
  have sum := A.sum_inverse i hi
  rw [Finset.sum_eq_single i] at sum
  · rw [A.inv, A.external_entry T ha hi, h] at sum
    simpa [ratio] using sum
  · intro k _ ne
    rw [A.inv]
    by_cases hk : active a k
    · have m := A.rank1 a i k k i
      rw [h,zero_mul] at m
      rw [A.external_entry T ha hi, A.external_entry T ha hk,ite_eq_right ne.symm,ite_eq_right ne,
        zero_add, zero_add]
      linear_combination (f a i k * f a k i * (skein e1)^2 * (b k * b i / u a)) * m
    · rw [A.supp a i k (.inr hk), zero_mul]
  · simp

theorem projected_entry (ha : external a) (hi : active a i) (k j : Path) :
    A.C a i k * A.P1 a k j =
    ((if i = k then g a i else 0) + f a i k * (skein e1 * A.P1 a k k)) * A.P1 a i j := by
  rw [A.external_entry T ha hi, add_mul, add_mul]
  have m := A.rank1 a i k k j
  congr 1
  · by_cases h : i = k
    · subst k; rfl
    · simp [h]
  · linear_combination (f a i k * skein e1) * m

theorem external_projection (ha : external a) : ∀ i, A.P1 a i i = p a i := by
  refine T.unique a ha _ (fun i h => A.supp1 a i i (.inl h)) ?_
  intro i hi
  have h := congrArg (fun M => M i i) (A.eigen a)
  change (A.C a * A.P1 a) i i = e1 * A.P1 a i i at h
  rw [Matrix.mul_apply] at h
  simp_rw [A.projected_entry T ha hi,← Finset.sum_mul] at h
  have u := mul_right_cancel₀ (A.projection_ne T ha hi) h
  rw [Finset.sum_add_distrib] at u
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] at u
  exact eq_sub_of_add_eq' u

theorem external_product (ha : external a) (hi : active a i) (hj : active a j) (k : Path) :
    A.C a i k * A.Ci a k j * A.P1 a j j =
      H a i k * (ratio a k j * H a k j) * A.P1 a i j := by
  rw [A.inv]
  by_cases hk : active a k
  · have proj (l m : Path) (hl : active a l) (hm : active a m) :
        A.C a l m * A.P1 a m j = H a l m * A.P1 a l j := by
      rw [A.projected_entry T ha hl,A.external_projection T ha,T.ordinary a l m ha hl hm]
    change A.C a i k * (ratio a k j * A.C a k j) * _ = _
    rw [mul_assoc,mul_assoc,proj k j hk hj]
    linear_combination (ratio a k j * H a k j) * proj i k hi hk
  · rw [A.supp a i k (.inr hk),T.support a i k (.inr hk)]
    simp

end Annulus
end CatLib.WZW.ExceptionalFour
