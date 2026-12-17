/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:32:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicDirectReduction
public import CatLib.Classification.RankFour.CubicLargeRatios
public import CatLib.Classification.RankFour.CubicAlignedLifts

/-! # The unbounded cubic branch enters the checked finite census -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization IntermediateField Parameters
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid fusionCategory_center
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A nonspherical, self-dual rank-four complex fusion category whose
Perron dimension generates a cubic field has Frobenius–Perron dimension
strictly less than one thousand. -/
theorem cubic_dimension_cutoff (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3) : fusionGlobalFPDim (C:=C) ℂ<1000 := by
  by_contra! big
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
  let E := signedSquaredDimension sd
  let K := ℚ⟮D⟯
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [deg];decide)
  have same : signedDimensionField sd=K := signedDimensionField_eq_perron_of_nonspherical sd
    (by simpa using Fintype.card_congr e.symm) ns
  let : IsGalois ℚ K := perronField_galois_of_eq sd same
  have gen := signed_codegree_cubic sd e hu ns deg
  change ℚ⟮E⟯=K at gen
  have eK : E∈K := by rw [←gen];exact mem_adjoin_simple_self ℚ E
  have dK : D∈K := mem_adjoin_simple_self ℚ D
  let E₀ : K := ⟨E,eK⟩
  obtain ⟨σ,ξ,τ,γ,fix,id0,shift,maximal,idE,π,perm⟩ := cubic_aligned_lifts K deg E₀
  let η (i) := γ.trans (τ i)
  let X i := (τ i D).re
  let Y i := (η i E).re
  let x i := (X i)⁻¹
  let y i := (Y i)⁻¹
  obtain ⟨⟨F,fN⟩,⟨G,gN⟩⟩ := cubic_actual_normalization sd e hu ns deg
  obtain ⟨samef,small,norm⟩ := cubic_actual_direct_reduction sd e hu ns deg big F G fN gN σ τ fix
  obtain ⟨dc,ac,df,af,_,_⟩ := cubic_dimension_rows sd e hu ns deg
  have dm := cubic_ordinary_mass e
  have em : (∑ i,positiveLiftDimension sd (e i)^2)=E := e.sum_comp (fun i => positiveLiftDimension sd i^2)
  obtain ⟨cx,Xp,xs,ux,A,s,_,_,_,_,_,_,hl⟩ :=
    F.arithmetic_data dc K df D dm rfl fN σ τ fix
  obtain ⟨cy,Yp,ys,uy,_⟩ := G.arithmetic_data ac K af E em gen gN ξ η shift
  let p := 1/(F.rationalCodegree:ℝ)
  have pp : p=1/3 ∨ p=1/4 := by rcases small with h|h <;> simp [p,h]
  have at0 : X 0=fusionGlobalFPDim (C:=C) ℂ := by
    change (τ 0 D).re=_
    rw [id0 ⟨D,dK⟩];rfl
  have zero : Y 0=(γ E).re := congrArg Complex.re idE
  have yl (i) : Y i≤Y 0 := (maximal i).trans_eq zero.symm
  have lead : Y 0<X 0 := by
    rw [at0,zero];exact (conjugate_signed_dimension_bounds sd γ ns).2.2
  have huge : x 0≤1/1000 := by
    dsimp only [x]
    rw [at0,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  have peq (i) : Y i=(τ (π i) E).re := congrArg Complex.re (perm i E₀)
  have n : (∏ i,x i)=∏ i,y i := by
    simp only [x,y,Finset.prod_inv_distrib]
    congr 1
    simp only [peq,Equiv.prod_comp π (fun i => (τ i E).re)]
    exact norm.symm
  have mom := cubic_actual_moment_inequality sd e hu ns deg F G
  rw [ux,uy,F.reciprocal_zero,G.reciprocal_zero,samef] at mom
  have low := hl (show 3≤F.rationalCodegree by omega)
  rw [ux] at low
  rw [samef] at ys
  apply cubic_large_spectra_obstruct p x y pp (fun i => inv_pos.mpr (Xp i)) (fun i => inv_pos.mpr (Yp i)) huge
    ((inv_lt_inv₀ (Xp 0) (Yp 0)).mpr lead) (fun i => (inv_le_inv₀ (Yp 0) (Yp i)).mpr (yl i)) xs ys n
    (by linarith only [low]) (by linarith only [mom])
  have mem : γ E∈K := by
    have he : ((γ.restrictNormal K E₀ : K):ℂ)=γ E := γ.restrictNormal_commutes K E₀
    rw [←he]
    exact Subtype.property _
  let w : K := ⟨γ E/D,K.div_mem mem dK⟩
  have int : IsIntegral ℤ (w:ℂ) := conjugate_perron_quotient sd γ
  obtain ⟨z,hz⟩ := cubic_trace_is_integer K σ τ fix w int
  refine ⟨z,?_⟩
  have val (i) : (τ i (w:ℂ)).re=x i/y i := by
    change (τ i (γ E/D)).re=(X i)⁻¹/(Y i)⁻¹
    rw [map_div₀,show τ i (γ E)=η i E from rfl,←cx i,←cy i,←Complex.ofReal_div,Complex.ofReal_re]
    change Y i/X i=_
    simp [div_eq_mul_inv,mul_comm]
  simpa only [Complex.intCast_re,Complex.re_sum,val] using congrArg Complex.re hz

end CatLib.RankFour
