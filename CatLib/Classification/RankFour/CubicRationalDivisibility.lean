/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:49:05 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicActualNorm
public import CatLib.Classification.RankFour.CubicRestriction
public import CatLib.Classification.RankFour.CubicTraceEvaluation

/-! # The ordinary rational codegree divides the signed rational codegree -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField
open scoped Classical IntermediateField

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- In the cubic case the ratio of the two rational codegrees is the
integer signed-character evaluation on the restriction of the central
Perron constituent. In particular the ratio is a positive integer. -/
theorem cubic_rational_codegree_dvd (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3)
    (F : Parameters.CubicFrame (Parameters.read (ordinaryTensor e)) (fun i => (fusionFPDim ℂ (e i).rep:ℂ)))
    (G : Parameters.CubicFrame (Parameters.read (signedTensor sd e)) (fun i => positiveLiftDimension sd (e i))) :
    (∑ i,F.r i^2) ∣ (∑ i,G.r i^2) := by
  obtain ⟨dc,_,df,af,dnz,anz⟩ := cubic_dimension_rows sd e hu ns degree
  let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
  let E := signedSquaredDimension sd
  let K := ℚ⟮D⟯
  let v : K := ⟨1/D,K.div_mem K.one_mem (mem_adjoin_simple_self ℚ D)⟩
  let f := ∑ i,F.r i^2
  let g := ∑ i,G.r i^2
  have fc : (f:ℂ)=∑ i,(F.r i:ℂ)^2 := by simp [f]
  have gc : (g:ℂ)=∑ i,(G.r i:ℂ)^2 := by simp [g]
  have fn : (f:ℂ)≠0 := fc.trans_ne (F.nz 0)
  have gn : (g:ℂ)≠0 := gc.trans_ne (G.nz 0)
  let u (i : Fin 4) : ℤ := if i=0 then 1 else 0
  have dmass := cubic_ordinary_mass e
  have amass : ∑ i,positiveLiftDimension sd (e i)^2=E := e.sum_comp (fun i => positiveLiftDimension sd i^2)
  have uf := F.restriction_trace K df degree u v (by
    simp only [u,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,dc.1,dmass];rfl)
  simp only [u,ite_true,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,F.rational.1,←fc] at uf
  obtain ⟨w,w0,val⟩ := perron_signed_restriction sd e hu
  let t := ∑ i,w i*G.r i
  have tc : (t:ℂ)=∑ i,(w i:ℂ)*G.r i := by simp [t]
  have En : E≠0 := amass ▸ anz
  have vg := G.restriction_trace K af degree w v (by
    rw [val,amass]
    change 1/D=E/D/E
    field_simp)
  rw [w0,Int.cast_one,←gc,←tc,uf] at vg
  have quot : (1:ℂ)/f=t/g := by linear_combination -vg
  have eq := (div_eq_div_iff fn gn).mp quot
  refine ⟨t,?_⟩
  exact_mod_cast (show (g:ℂ)=(f:ℂ)*t by linear_combination eq)

end CatLib.RankFour
