/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:52:13 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.SphericalDescent

/-! # The ordinary and signed tensors of a possible nonspherical category -/

@[expose] public section

namespace CatLib.RankFour

open CategoryTheory CategoryTheory.MonoidalCategory CatLib.SelfDualSphericalization

theorem Parameters.absolute_tensor (p : Parameters) (i j k : Fin 4) :
    p.absolute.tensor i j k = |p.tensor i j k| := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Parameters.absolute,Parameters.tensor,selfDualTable,Matrix.cons_val]

theorem Parameters.absolute_casimir_trace (p : Parameters) :
    p.absolute.casimir.trace = p.casimir.trace := by
  simp only [Parameters.trace_casimir, Parameters.squaredNorm, Parameters.absolute_tensor, sq_abs]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Saturation of the ten signed multiplicities gives an actual spherical structure. -/
theorem spherical_of_absolute_parameters (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ)
    (h : (Parameters.read (signedTensor sd e)).absolute = Parameters.read (ordinaryTensor e)) :
    AdmitsSphericalStructure C := by
  apply spherical_of_equal_casimir_trace sd e e hu
  have tr := (Parameters.read (signedTensor sd e)).absolute_casimir_trace
  rw [h] at tr
  change casimirTrace (Parameters.read (ordinaryTensor e)).tensor =
    casimirTrace (Parameters.read (signedTensor sd e)).tensor at tr
  simpa only [read_signedTensor sd e hu, read_ordinaryTensor sd e hu] using tr.symm

omit [Fintype (SimpleClass C)] in
/-- Domination and parity for the coefficients of the actual spherical cover. -/
theorem signedTensor_entry (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (i j k : Fin 4) :
    |signedTensor sd e i j k| ≤ ordinaryTensor e i j k ∧
      Even (ordinaryTensor e i j k + signedTensor sd e i j k) := by
  obtain ⟨hb,hp⟩ := signedCoefficient_bounds sd (e i) (e j) (e k)
  refine ⟨hb, ?_⟩
  rw [Int.modEq_iff_dvd] at hp
  rcases hp with ⟨v,hv⟩
  exact ⟨v+signedTensor sd e i j k, by
    change (fusionMultiplicity ℂ _ _ _ : ℤ) + signedCoefficient .. = _
    dsimp only [signedTensor]
    omega⟩

end CatLib.RankFour
