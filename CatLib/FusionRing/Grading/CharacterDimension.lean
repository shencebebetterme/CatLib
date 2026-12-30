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

include prod in
/-- With faithful grading, the sum over all simples is the order of the
group times the contribution of the neutral component. -/
theorem characterWeight_eq_card_mul_neutral [Fintype G] (faith : γ.IsFaithful) (nz : ∀ i, d i ≠ 0) :
    ∑ i, d i * d (B.dual i) = (Fintype.card G : k) * B.componentCharacterWeight γ d 1 := by
  have equal (g : G) : B.componentCharacterWeight γ d g = B.componentCharacterWeight γ d 1 := by
    obtain ⟨a, ha⟩ := faith g
    simpa only [ha,mul_one] using (B.componentCharacterWeight_translate γ d prod a (nz a) 1).symm
  calc
    _ = ∑ g : G, B.componentCharacterWeight γ d g := by simp [componentCharacterWeight, componentPairing, sum_comm]
    _ = _ := by simp [equal]

end CatLib.BasedRingData
