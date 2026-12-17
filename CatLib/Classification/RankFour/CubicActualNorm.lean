/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:46:02 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicFrameNorm
public import CatLib.Classification.RankFour.CasimirDNumbers
public import CatLib.Classification.RankFour.CharacterSpectrum

/-! # The two cubic trace and norm normalizations in a rank-four category -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField Polynomial
open scoped IntermediateField Classical

/-- Equation (8.8), with the rational codegree and all three embeddings
belonging to the indicated character table. -/
def Parameters.CubicFrame.HasNormalizedCodegree {P : Parameters} {d : Fin 4 → ℂ}
    (F : Parameters.CubicFrame P d) (H : ℂ) : Prop :=
  let r := (∑ i,F.r i^2).natAbs
  let v (j : Fin 3) := (F.τ j H).re
  ∃ A s : ℕ,0<A ∧ 0<s ∧ (∑ i,v i)=(r:ℝ)*A ∧ (∏ i,v i)=(r:ℝ)^3*s^2 ∧
    ∀ i,(v i/r)^3-A*(v i/r)^2+((r:ℝ)-1)*s^2*(v i/r)-s^2=0

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
theorem cubic_ordinary_mass (e : Fin 4 ≃ SimpleClass C) :
    (∑ i,(fusionFPDim ℂ (e i).rep:ℂ)^2)=(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by
  rw [←categoryTable_globalFPDim ℂ e]
  simp [FusionTable.globalFPDim,categoryTable_fpDim]

/-- Without a dimension bound, both actual cubic character orbits satisfy
the normalized trace and square norm formulas of Lemma 8.3. -/
theorem cubic_actual_normalization (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3) :
    let d (i : Fin 4) := (fusionFPDim ℂ (e i).rep:ℂ)
    let a (i : Fin 4) := positiveLiftDimension sd (e i)
    let O := Parameters.read (ordinaryTensor e)
    let S := Parameters.read (signedTensor sd e)
    (∃ F : Parameters.CubicFrame O d,F.HasNormalizedCodegree (fusionGlobalFPDim (C:=C) ℂ:ℂ)) ∧
    (∃ F : Parameters.CubicFrame S a,F.HasNormalizedCodegree (signedSquaredDimension sd)) := by
  intro d a O S
  let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
  let E := signedSquaredDimension sd
  let K := ℚ⟮D⟯
  obtain ⟨dc,ac,df,af,dnz,anz⟩ := cubic_dimension_rows sd e hu ns degree
  have same : signedDimensionField sd=K := by
    change adjoin ℚ (Set.range (positiveLiftDimension sd))=K
    have rg : Set.range (positiveLiftDimension sd)=Set.range a := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩;exact ⟨e.symm i,by simp [a]⟩
      · rintro ⟨i,rfl⟩;exact ⟨e i,rfl⟩
    exact (congrArg (adjoin ℚ) rg).trans af
  let : IsGalois ℚ K := perronField_galois_of_eq sd same
  have gm : ℚ⟮E⟯=K := signed_codegree_cubic sd e hu ns degree
  have dmass : ∑ i,d i^2=D := cubic_ordinary_mass e
  have amass : ∑ i,a i^2=E := e.sum_comp (fun i => positiveLiftDimension sd i^2)
  have dnum : CatLib.IsDNumber D := by
    apply casimir_root_isDNumber sd e hu
    rw [eval_mul,←dmass,←read_ordinaryTensor sd e hu,Parameters.characterCasimir_root _ dc,zero_mul]
  have aNum := signedSquaredDimension_isDNumber sd
  change adjoin ℚ (Set.range d)=K at df
  change adjoin ℚ (Set.range a)=K at af
  let : IsGalois ℚ (adjoin ℚ (Set.range d)) := df ▸ inferInstanceAs (IsGalois ℚ K)
  let : IsGalois ℚ (adjoin ℚ (Set.range a)) := af ▸ inferInstanceAs (IsGalois ℚ K)
  obtain ⟨F⟩ := O.cubic_frame dc (df ▸ degree) dnz
  obtain ⟨G⟩ := S.cubic_frame ac (af ▸ degree) anz
  constructor
  · refine ⟨F,?_⟩
    change F.HasNormalizedCodegree D
    rw [←dmass]
    exact F.normalized_codegrees dc (df ▸ degree) (by rw [dmass,df]) (dmass ▸ dnum)
  · refine ⟨G,?_⟩
    change G.HasNormalizedCodegree E
    rw [←amass]
    exact G.normalized_codegrees ac (af ▸ degree) (by rw [amass,af,gm]) (amass ▸ aNum)

end CatLib.RankFour
