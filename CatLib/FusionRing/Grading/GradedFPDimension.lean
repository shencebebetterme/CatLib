/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Dimension.FusionFPDimension

/-! # Dimensions of the components of a faithfully graded fusion ring -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CatLib.BasedRingData
variable {ι A G : Type*} [Ring A] [Fintype ι] [Group G] (B : BasedRingData ι A)
  (γ : B.toPositiveBasis.Grading G)

/-- The sum of squared simple dimensions in one homogeneous component. -/
def componentFPDim (g : G) : ℝ := ∑ i, if γ.degree i = g then B.fpDim (B.basis i) ^ 2 else 0

/-- EGNO 3.5.2. Translation by the degree of any basis vector preserves the sum
of squared dimensions in a component. -/
theorem componentFPDim_translate (hu : B.IsUnital) (a : ι) (g : G) :
    B.componentFPDim γ g = B.componentFPDim γ (γ.degree a * g) := by
  classical
  let d (i : ι) := B.fpDim (B.basis i)
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  have prod (b : ι) : ∑ j, (B.coeff a b j : ℝ) * d j = d a * d b := by
    have eq : f (B.basis a * B.basis b) = f (B.basis a) * f (B.basis b) := f.map_mul _ _
    conv at eq => lhs; rw [← B.sum_coeff_smul a b, map_sum]
    change (∑ j, (B.coeff a b j : ℝ) * f (B.basis j)) = f (B.basis a) * f (B.basis b)
    simpa [map_zsmul, zsmul_eq_mul] using eq
  have reg (j : ι) : ∑ b, (B.coeff a b j : ℝ) * d b = d a * d j :=
    ((B.fpDim_isRegularElement hu).2 (B.basis a) j).1
  have term (b j : ι) :
      (if γ.degree b = g then (B.coeff a b j : ℝ) * d b * d j else 0) =
      (if γ.degree j = γ.degree a * g then (B.coeff a b j : ℝ) * d b * d j else 0) := by
    by_cases h : B.coeff a b j = 0
    · simp [h]
    · simp [γ.mul_degree a b j h]
  have sumG : d a * B.componentFPDim γ g =
      ∑ b, ∑ j, if γ.degree b = g then (B.coeff a b j : ℝ) * d b * d j else 0 := by
    rw [componentFPDim, Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases h : γ.degree b = g
    · simp only [h, ite_true]
      change d a * d b ^ 2 = _
      calc
        _ = (∑ j, (B.coeff a b j : ℝ) * d j) * d b := by rw [prod]; ring
        _ = _ := by rw [sum_mul]; apply sum_congr rfl; intros; ring
    · simp [h]
  have sumH : d a * B.componentFPDim γ (γ.degree a * g) =
      ∑ j, ∑ b, if γ.degree j = γ.degree a * g then (B.coeff a b j : ℝ) * d b * d j else 0 := by
    rw [componentFPDim, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : γ.degree j = γ.degree a * g
    · simp only [h, ite_true]
      change d a * d j ^ 2 = _
      rw [← sum_mul, reg]
      ring
    · simp [h]
  apply mul_left_cancel₀ (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) a).ne'
  rw [sumG, sumH]
  simp_rw [term]
  exact sum_comm

/-- In a faithful grading all components have the dimension of the neutral component. -/
theorem componentFPDim_eq_neutral (hu : B.IsUnital) (hf : γ.IsFaithful) (g : G) :
    B.componentFPDim γ g = B.componentFPDim γ 1 := by
  obtain ⟨a, ha⟩ := hf g
  simpa [ha] using (B.componentFPDim_translate γ hu a 1).symm

/-- The total FP dimension of a fusion ring with a faithful finite-group grading
is the group order times the dimension of the neutral component. -/
theorem globalFPDim_eq_card_mul_neutral [Fintype G] (hu : B.IsUnital) (hf : γ.IsFaithful) :
    B.globalFPDim = Fintype.card G * B.componentFPDim γ 1 := by
  classical
  calc
    B.globalFPDim = ∑ g : G, B.componentFPDim γ g := by
      simp only [componentFPDim, PositiveBasis.globalFPDim]
      rw [sum_comm]
      simp
    _ = _ := by simp [B.componentFPDim_eq_neutral γ hu hf]

end CatLib.BasedRingData
