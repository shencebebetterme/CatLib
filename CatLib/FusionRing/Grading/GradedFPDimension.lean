/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Dimension.FusionFPDimension
public import CatLib.FusionRing.CharacterOrthogonality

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

/-- The FP character agrees with its dual, so its component pairing
specializes to the sum of squared FP dimensions. -/
theorem componentFPDim_eq_characterWeight (g : G) :
    B.componentFPDim γ g =
      B.componentCharacterWeight γ (fun i => B.fpDim (B.basis i)) g := by
  simp [componentFPDim,componentCharacterWeight,componentPairing,B.fpDim_dual,pow_two]

/-- EGNO 3.5.2. Translation by the degree of any basis vector preserves the sum
of squared dimensions in a component. -/
theorem componentFPDim_translate (hu : B.IsUnital) (a : ι) (g : G) :
    B.componentFPDim γ g = B.componentFPDim γ (γ.degree a * g) := by
  let tr := B.isTransitive_of_unital hu
  rw [B.componentFPDim_eq_characterWeight, B.componentFPDim_eq_characterWeight]
  exact B.componentCharacterWeight_translate γ _
    (fun i j => (B.character_mul_basis (B.fpDimRingHom hu tr) i j).symm)
    a (B.fpDim_basis_pos hu tr a).ne' g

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
