/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:15:19 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.ReconstructionReturning

/-! # Gauge independence of the Clifford relation

In a two-path block the diagonal entries and the product of the two
opposite entries suffice. In every block the products along a path are
determined up to a common factor depending on its endpoints. Thus a
finite check in one gauge establishes the relation for the actual crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1000000

theorem paired.two {a : Target} (ha : paired a) {i j k : Path}
    (hi : active a i) (hj : active a j) (hk : active a k) (ne : i ≠ j) :
    k = i ∨ k = j :=
  (show ∀ a, paired a → ∀ i j k, active a i → active a j → active a k → i ≠ j →
    k = i ∨ k = j by decide +kernel) a ha i j k hi hj hk ne

namespace Annulus
variable (A : Annulus) {p : Target → Path → ℂ} {w r : Path → ℂ}
    {H : Target → Matrix Path Path ℂ} (T : Arithmetic p w r H)
    {a : Target} {i j : Path}

include T

theorem paired_diag (ha : paired a) (hi : active a i) :
    A.C a i i = H a i i := by
  rw [A.entry hi (T.denom a i i hi hi (.inr rfl)), A.zero0 a ha.ne,
    A.zero1 a ha.absent,T.pair_diag a i ha hi]
  simp

theorem paired_product (ha : paired a) (hi : active a i) (k : Path) :
    A.C a i k * A.Ci a k i = H a i k * (ratio a k i * H a k i) := by
  have eq (l : Path) (h : l = i) :
      A.C a i l * A.Ci a l i = H a i l * (ratio a l i * H a l i) := by
    subst l
    rw [A.inv,A.paired_diag T ha hi]; rfl
  by_cases ne : k = i
  · exact eq k ne
  by_cases hk : active a k
  · have sum := (A.sum_inverse i hi).trans (T.pair_inv a i ha hi).symm
    rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_eq_single k] at sum
    · exact sub_eq_zero.mp sum
    · intro l _ h
      by_cases hl : active a l
      · exact sub_eq_zero.mpr (eq l ((ha.two hk hi hl ne).resolve_left h))
      · rw [A.supp a i l (.inr hl),T.support a i l (.inr hl),zero_mul,zero_mul,sub_zero]
    · simp
  · rw [A.supp a i k (.inr hk),T.support a i k (.inr hk),zero_mul,zero_mul]

/-- Simultaneous rescaling for every path connecting the same two endpoints. -/
theorem products (hi : active a i) (hj : active a j) :
    ∃ x y : ℂ, x ≠ 0 ∧ ∀ k, A.C a i k * A.Ci a k j * x =
      H a i k * (ratio a k j * H a k j) * y := by
  have cases := (show ∀ a i, active a i → external a ∨ a = 6 ∨ paired a by decide +kernel) a i hi
  rcases cases with ha|rfl|ha
  · exact ⟨_,_,A.projection_ne T ha hj,A.external_product T ha hi hj⟩
  · exact ⟨_,_,T.vacuum_ne j,A.returning_product T i j⟩
  · by_cases ne : i = j
    · subst j
      exact ⟨1,1,one_ne_zero,fun k => congrArg (· * 1) (A.paired_product T ha hi k)⟩
    refine ⟨H a i j,A.C a i j,T.pair_ne a i j ha hi hj ne,?_⟩
    intro k
    by_cases hk : active a k
    · rw [A.inv]
      unfold ratio
      rcases ha.two hi hj hk ne with rfl|rfl
      · rw [A.paired_diag T ha hi]
        ring
      · rw [A.paired_diag T ha hj]
        ring
    · rw [A.supp a i k (.inr hk),T.support a i k (.inr hk)]
      simp

/-- The arithmetic Clifford relation holds for all crossing matrices
compatible with the two-strand identities. -/
theorem spin_check {spin : Path → Matrix (Fin 2) (Fin 2) ℂ} (S : SpinCheck H spin) :
    ∀ a i j l t, ∑ k, ((spin i * spin k) l t + (spin k * spin j) l t) *
      (A.C a i k * A.Ci a k j) = 0 := by
  intro a i j l t
  by_cases hi : active a i
  · by_cases hj : active a j
    · obtain ⟨x,y,nx,h⟩ := A.products T hi hj
      apply mul_right_cancel₀ nx
      rw [zero_mul, ← zero_mul y,← S a i j l t hi hj,Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_assoc _ (_ * _) x,h,← mul_assoc]
    · refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [A.inv,A.supp a k j (.inr hj)]
      simp
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [A.supp a i k (.inl hi)]
    simp

end Annulus
end CatLib.WZW.ExceptionalFour
