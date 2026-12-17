/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:22:23 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicSectorTrace
public import CatLib.Classification.RankFour.CubicForcedWeight
public import CatLib.Classification.RankFour.CubicActualNorm
public import CatLib.Classification.RankFour.CentralDimensionField

/-! # The corrected moment inequality for both actual rank-four cubic frames -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization IntermediateField Parameters
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

/-- The real reciprocal of one of the four formal codegrees. -/
def Parameters.CubicFrame.reciprocal {P : Parameters} {d : Fin 4→ℂ} (F : Parameters.CubicFrame P d)
    (j : Fin 4) : ℝ := ((cubicCodegrees F.r F.τ d j)⁻¹).re

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- The induced unit and its sign translate give the left hand side of
(8.7), for the ordinary and signed character frames of the category. -/
theorem cubic_frame_moment_inequality {Q : Parameters} (G : CubicFrame Q
    (fun i => positiveLiftDimension sd (e i))) (hu : e 0=fusionUnitClass ℂ)
    (P : Bool→Parameters) (tab : ∀ b,(P b).tensor=if b then signedTensor sd e else ordinaryTensor e)
    (d : Bool→Fin 4→ℂ) (ch : ∀ b,(P b).IsCharacter (d b)) (F : ∀ b,CubicFrame (P b) (d b))
    (K : IntermediateField ℚ ℂ) [IsGalois ℚ K] (deg : Module.finrank ℚ K=3)
    (eq : adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))=K)
    (gen : ∀ b,adjoin ℚ (Set.range (d b))=K) :
    (∑ b : Bool,((3/2)*(∑ j,(F b).reciprocal j^2)+(F b).reciprocal 0-2*(F b).reciprocal 0^2))≤9/7 := by
  subst K
  let K := adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [deg];decide)
  obtain ⟨σ,τ,lift,bound⟩ := cubic_forced_weight_bound sd e G hu deg
  obtain ⟨Z,dim⟩ := cubic_induced_unit_spectrum sd e hu P tab d ch F
  let H b := cubicCodegrees (F b).r (F b).τ (d b)
  let a (b : Bool) (j : Fin 4) (i : Fin 3) := (τ i ((2*H b j)⁻¹)).re
  let w (z : SimpleClass (Center (Cover sd))) := ∑ i,(τ i (cubicCorrectedWeight sd e G z)).re
  have term (b j) : w (Z (b,j)).1 =
      (∑ i,a b j i^2)-(∑ i,a b j i)^2/3+(∑ i,a b j i)/6 := by
    dsimp only [w]
    rw [cubic_trace_weight_formula sd e G _ σ τ lift,dim,
      (cubic_sector_unit_signs sd e hu (Z (b,j)).1 (Z (b,j)).2).1]
    simp only [Int.cast_one,one_mul]
    rfl
  change 2*(∑ z : ↥(inducedUnitSupport (C:=Cover sd)),w z.1)≤_ at bound
  rw [←Z.sum_comp,Fintype.sum_prod_type,Finset.mul_sum] at bound
  have value (b : Bool) : 2*(∑ j,w (Z (b,j)).1) =
      (3/2)*(∑ j,(F b).reciprocal j^2)+(F b).reciprocal 0-2*(F b).reciprocal 0^2 := by
    simp only [term]
    exact (F b).sector_trace (ch b) K (gen b) σ τ lift
  simpa only [value] using bound

/-- Under the cubic nonspherical hypothesis both actual quadruples obey
the corrected six-moment bound, without a dimension cutoff. -/
theorem cubic_actual_moment_inequality (hu : e 0=fusionUnitClass ℂ) (ns : ¬ AdmitsSphericalStructure C)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3)
    (F : CubicFrame (Parameters.read (ordinaryTensor e)) (fun i => (fusionFPDim ℂ (e i).rep:ℂ)))
    (G : CubicFrame (Parameters.read (signedTensor sd e)) (fun i => positiveLiftDimension sd (e i))) :
    (3/2)*((∑ j,F.reciprocal j^2)+∑ j,G.reciprocal j^2)+
      (F.reciprocal 0-2*F.reciprocal 0^2)+(G.reciprocal 0-2*G.reciprocal 0^2)≤9/7 := by
  let K := ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯
  let d : Bool→Fin 4→ℂ
    | false,i => (fusionFPDim ℂ (e i).rep:ℂ)
    | true,i => positiveLiftDimension sd (e i)
  let P : Bool→Parameters
    | false => Parameters.read (ordinaryTensor e)
    | true => Parameters.read (signedTensor sd e)
  let frames (b : Bool) : CubicFrame (P b) (d b) := by cases b;exact F;exact G
  obtain ⟨ofr,sfr,ogen,sgen,_,_⟩ := cubic_dimension_rows sd e hu ns deg
  have same : signedDimensionField sd=K := signedDimensionField_eq_perron_of_nonspherical sd
    (by simpa using Fintype.card_congr e.symm) ns
  let : IsGalois ℚ K := perronField_galois_of_eq sd same
  have h := cubic_frame_moment_inequality sd e G hu P (by
    intro b;cases b;exact read_ordinaryTensor sd e hu;exact read_signedTensor sd e hu) d
    (by intro b;cases b;exact ofr;exact sfr) frames K deg sgen
    (by intro b;cases b;exact ogen;exact sgen)
  rw [Fintype.sum_bool] at h
  change (3/2)*(∑ j,G.reciprocal j^2)+G.reciprocal 0-2*G.reciprocal 0^2+
    ((3/2)*(∑ j,F.reciprocal j^2)+F.reciprocal 0-2*F.reciprocal 0^2) ≤ 9/7 at h
  linarith only [h]

end CatLib.RankFour
