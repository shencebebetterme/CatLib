/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:12:49 +08:00
-/
module

public import CatLib.FusionRing.Grading.GradedFPDimension

/-! # Categorical character weights in a group grading

The translation argument for a positive Frobenius–Perron character also works
for any character nonzero on the simple basis. The product d(i)d(i*) is
essential for a pivotal structure which is not spherical.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open Finset
open scoped Classical
variable {ι A G k : Type*} [Ring A] [Fintype ι] [Group G] [Field k]
    (B : BasedRingData ι A) (γ : B.toPositiveBasis.Grading G)
    (d : ι → k) (prod : ∀ a b, ∑ j, (B.coeff a b j : k) * d j = d a * d b)

/-- The formal categorical dimension in a graded component for the character d. -/
def componentCharacterWeight (g : G) : k := ∑ i, if γ.degree i = g then d i * d (B.dual i) else 0

include prod in
/-- If d(a) is nonzero, translation by its degree preserves the sum of
d(i)d(i*) in each component. -/
theorem componentCharacterWeight_translate (a : ι) (ha : d a ≠ 0) (g : G) :
    B.componentCharacterWeight γ d g = B.componentCharacterWeight γ d (γ.degree a * g) := by
  have dual (j : ι) : ∑ b, (B.coeff a b j : k) * d (B.dual b) = d (B.dual j) * d a := by
    simp_rw [B.coeff_rotate a]
    rw [← prod]
    exact Equiv.sum_comp B.dual (fun b => (B.coeff (B.dual j) a b : k) * d b)
  have support (b j : ι) :
      (if γ.degree b = g then (B.coeff a b j : k) * d j * d (B.dual b) else 0) =
      (if γ.degree j = γ.degree a * g then (B.coeff a b j : k) * d j * d (B.dual b) else 0) := by
    by_cases z : B.coeff a b j = 0
    · simp [z]
    · simp [γ.mul_degree a b j z]
  apply mul_left_cancel₀ ha
  calc
    _ = ∑ b, ∑ j, if γ.degree b = g then (B.coeff a b j : k) * d j * d (B.dual b) else 0 := by
      rw [componentCharacterWeight, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases hg : γ.degree b = g
      · simp only [hg, ite_true]
        rw [← sum_mul, prod, mul_assoc]
      · simp [hg]
    _ = ∑ j, ∑ b, if γ.degree j = γ.degree a * g then (B.coeff a b j : k) * d j * d (B.dual b) else 0 := by
      simp_rw [support]; exact sum_comm
    _ = _ := by
      rw [componentCharacterWeight, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hg : γ.degree j = γ.degree a * g
      · simp only [hg, ite_true]
        calc
          _ = (∑ b, (B.coeff a b j : k) * d (B.dual b)) * d j := by
            rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
          _ = _ := by rw [dual]; ring
      · simp [hg]

include prod in
/-- With faithful grading, the sum over all simples is the order of the
group times the contribution of the neutral component. -/
theorem characterWeight_eq_card_mul_neutral [Fintype G] (faith : γ.IsFaithful) (nz : ∀ i, d i ≠ 0) :
    ∑ i, d i * d (B.dual i) = (Fintype.card G : k) * B.componentCharacterWeight γ d 1 := by
  have equal (g : G) : B.componentCharacterWeight γ d g = B.componentCharacterWeight γ d 1 := by
    obtain ⟨a, ha⟩ := faith g
    simpa only [ha,mul_one] using (B.componentCharacterWeight_translate γ d prod a (nz a) 1).symm
  calc
    _ = ∑ g : G, B.componentCharacterWeight γ d g := by simp [componentCharacterWeight, sum_comm]
    _ = _ := by simp [equal]

end CatLib.BasedRingData

