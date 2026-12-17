/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:29:50 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicArithmeticData
public import CatLib.Classification.RankFour.CubicRationalDivisibility
public import CatLib.Classification.RankFour.CubicMomentReduction

/-! # Direct cubic reduction for an actual nonspherical category -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization IntermediateField Parameters
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

private theorem nat_dvd_of_integral_ratio (m n : ℕ) (pos : 0<m) (int : IsIntegral ℤ ((n:ℂ)/m)) : m∣n := by
  let q : ℚ := n/m
  have val : (q:ℂ)=(n:ℂ)/m := by simp [q]
  have integral : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (B:=ℂ)).mp
    change IsIntegral ℤ (q:ℂ)
    rw [val];exact int
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  change (z:ℚ)=n/m at hz
  have h : (n:ℤ)=(m:ℤ)*z := by
    exact_mod_cast ((div_eq_iff (by exact_mod_cast pos.ne' : (m:ℚ)≠0)).mp hz.symm).trans (mul_comm ..)
  exact_mod_cast (show (m:ℤ)∣n from ⟨z,h⟩)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- If an actual nonspherical rank-four category has cubic Perron field
and dimension at least one thousand, the rational codegrees agree and
are three or four, and the two cubic norms agree. -/
theorem cubic_actual_direct_reduction (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3)
    (big : 1000≤fusionGlobalFPDim (C:=C) ℂ)
    (F : CubicFrame (Parameters.read (ordinaryTensor e)) (fun i => (fusionFPDim ℂ (e i).rep:ℂ)))
    (G : CubicFrame (Parameters.read (signedTensor sd e)) (fun i => positiveLiftDimension sd (e i)))
    (ordinary : F.HasNormalizedCodegree (fusionGlobalFPDim (C:=C) ℂ:ℂ))
    (signed : G.HasNormalizedCodegree (signedSquaredDimension sd)) :
    let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
    let E := signedSquaredDimension sd
    let K := ℚ⟮D⟯
    ∀ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)),(∀ i (x : K),τ i x=σ i x) →
      G.rationalCodegree=F.rationalCodegree ∧ (F.rationalCodegree=3 ∨ F.rationalCodegree=4) ∧
      (∏ i,(τ i E).re)=∏ i,(τ i D).re := by
  intro D E K σ τ lift
  let f := F.rationalCodegree
  let g := G.rationalCodegree
  let x (i) := (τ i D).re
  let y (i) := (τ i E).re
  let u := ∑ i,F.reciprocal i^2
  let v := ∑ i,G.reciprocal i^2
  have dm := cubic_ordinary_mass e
  have em : (∑ i,positiveLiftDimension sd (e i)^2)=E := e.sum_comp (fun i => positiveLiftDimension sd i^2)
  obtain ⟨dc,ac,df,af,_,_⟩ := cubic_dimension_rows sd e hu ns deg
  have gm := signed_codegree_cubic sd e hu ns deg
  obtain ⟨cx,xp,_,_,A,s,_,sp,_,N,TC,mu,lower⟩ :=
    F.arithmetic_data dc K df D dm rfl ordinary σ τ lift
  obtain ⟨cy,yp,_,_,B,t,_,tp,_,M,SC,mv,_⟩ :=
    G.arithmetic_data ac K af E em gm signed σ τ lift
  change (∏ i,x i)=(f:ℝ)^3*s^2 at N
  change (∏ i,y i)=(g:ℝ)^3*t^2 at M
  have small : 3≤f := by
    by_contra! h
    have e' := F.rationalCodegree_pos.2
    change (f:ℤ)=_ at e'
    exact big.not_gt (cubic_small_ordinary_codegree_cutoff sd e hu ns F (by omega))
  have divides : f∣g := by
    have z := cubic_rational_codegree_dvd sd e hu ns deg F G
    rw [←F.rationalCodegree_pos.2,←G.rationalCodegree_pos.2] at z
    exact_mod_cast z
  let m := f^3*s^2
  let n := g^3*t^2
  have mp : 0<m := by dsimp [m];positivity
  have np : 0<n := by dsimp [n,g];have := G.rationalCodegree_pos.1;positivity
  have nx : (m:ℂ)=∏ i,τ i D := by
    dsimp [m];push_cast
    have h := congrArg Complex.ofReal N.symm
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_prod,x,cx] using h
  have ny : (n:ℂ)=∏ i,τ i E := by
    dsimp [n];push_cast
    have h := congrArg Complex.ofReal M.symm
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_prod,y,cy] using h
  have nt : IsIntegral ℤ ((n:ℂ)/m) := by
    rw [nx,ny,←Finset.prod_div_distrib]
    have h : IsIntegral ℤ (E/D) := conjugate_perron_quotient sd (AlgEquiv.refl)
    apply IsIntegral.prod _ fun i _ => ?_
    rw [←map_div₀]
    exact h.map ((τ i).toAlgHom.restrictScalars ℤ)
  obtain ⟨k,km⟩ := nat_dvd_of_integral_ratio m n mp nt
  have norm : g^3*t^2=k*(f^3*s^2) := km.trans (mul_comm ..)
  have kp : 0<k := by by_contra! zero;have := Nat.eq_zero_of_le_zero zero;simp_all
  have gn := G.rationalCodegree_pos.1
  have normy : (∏ i,y i)=(k:ℝ)*(∏ i,x i) := by
    rw [M,N];exact_mod_cast norm
  have dom : (∑ i,y i)+g≤(∑ i,x i)+f := by
    have opoly := F.casimirPolynomial dc
    have spoly := G.casimirPolynomial ac
    rw [read_ordinaryTensor sd e hu] at opoly
    rw [read_signedTensor sd e hu] at spoly
    let ofam := cubicCodegrees F.r F.τ (fun i => (fusionFPDim ℂ (e i).rep:ℂ))
    let sfam := cubicCodegrees G.r G.τ (fun i => positiveLiftDimension sd (e i))
    have tdom := signed_trace_le_ordinary sd e ofam sfam opoly spoly
    rw [←casimirTrace_eq_sum_roots _ sfam spoly,←casimirTrace_eq_sum_roots _ ofam opoly] at tdom
    rw [←TC,←SC,read_ordinaryTensor sd e hu,read_signedTensor sd e hu]
    simpa only [Complex.intCast_re] using tdom
  have moment := cubic_actual_moment_inequality sd e hu ns deg F G
  rw [F.reciprocal_zero,G.reciprocal_zero] at moment
  change v=cubicJ (1/(g:ℝ))-2*(∑ i,y i)/(∏ i,y i) at mv
  rw [normy] at mv
  obtain ⟨same,low,one⟩ := cubic_moment_reduction small divides gn kp sp (Finset.sum_pos (fun i _ => xp i) Finset.univ_nonempty)
    (Finset.prod_pos fun i _ => xp i) dom norm mu mv (lower small) moment
  exact ⟨same,low,by simpa only [one,Nat.cast_one,one_mul] using normy⟩

end CatLib.RankFour
