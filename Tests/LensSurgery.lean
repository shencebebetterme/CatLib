import CatLib.TQFT.LensSurgery

/-! # Detecting the Frobenius–Schur exponent from lens presentations -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionCenter CatLib.TQFT.LinkDiagram
open scoped Classical MatrixGroups
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Center C))] (p : PivotalStructure C) (hs : p.IsSpherical)

example : centerLens p hs 1 = centerLens p hs (-1) := by simp

example :
    letI := FusionCategory.center ℂ C
    centerLens p hs (frobeniusSchurExponent p hs : ℤ) = 1 := by
  let := FusionCategory.center ℂ C
  exact (centerLens_eq_one_iff p hs _).mpr (dvd_refl _)

example (n : ℕ) :
    letI := FusionCategory.center ℂ C
    regularIndicator p n = (centerSurgeryRank p hs : ℂ) ↔
      frobeniusSchurExponent p hs ∣ n + 1 := by
  let := FusionCategory.center ℂ C
  rw [← centerLens_eq_one_iff p hs, centerLens_eq_regularIndicator,
    div_eq_one_iff_eq (centerSurgeryRank p hs).ne_zero]

example (n : ℕ)
    (co : letI := FusionCategory.center ℂ C
          (n + 1).Coprime (frobeniusSchurExponent p hs)) :
    centerLens p hs ((n + 1 : ℕ) : ℤ) ≠ 0 := by
  obtain ⟨σ, h⟩ := centerLens_coprime p hs n co
  rw [h]
  exact inv_ne_zero ((map_ne_zero σ).mpr (centerSurgeryRank p hs).ne_zero)

example (m : ℤ) : ‖centerLens p hs (-m)‖ ≤ 1 := by
  rw [centerLens_neg, Complex.norm_conj]
  exact centerLens_norm_le_one p hs m

#print axioms RibbonStructure.kirbyUnknot_eq_zero_framing_iff
#print axioms centerSurgeryRank_sq
#print axioms centerSurgeryCorrection
#print axioms centerLens_zero
#print axioms centerLens_one
#print axioms centerLens_neg_one
#print axioms centerLens_modularWord
#print axioms centerLens_eq_regularIndicator
#print axioms centerLens_norm_le_one
#print axioms centerLens_neg
#print axioms centerLens_periodic
#print axioms centerLens_eq_one_iff
#print axioms centerLens_periodic_iff
#print axioms centerLens_coprime
