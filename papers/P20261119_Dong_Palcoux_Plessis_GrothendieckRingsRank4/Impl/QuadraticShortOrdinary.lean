/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticCoarseData
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticComplements
public import CatLib.Classification.RankFour.QuadraticUnitTraces
public import CatLib.Classification.RankFour.ShortQuadraticSpectra
public import CatLib.Classification.RankFour.ShortOrdinaryDimension

/-! # Ordinary short complementary orbit in the quadratic dimension field

The four ordinary and four signed codegrees provide the integral trace,
norm and discriminant data for the unit-norm case of the finite census.
-/
@[expose] public section
noncomputable section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization IntermediateField
open scoped IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem natural_complementary_pair (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C) (S : QuadraticSpectrumData sd e) (signed : Bool) :
    let f := if signed then S.g else S.f
    ∃ t l : ℕ,(t:ℝ)=f 2+f 3 ∧ (l:ℝ)=f 2*f 3 := by
  intro f
  obtain ⟨t,l,ht,hl⟩ := S.vieta sd e hu ns signed
  change (t:ℝ)=f 2+f 3 at ht
  change (l:ℝ)=f 2*f 3 at hl
  have pos (i) : 0<f i := by cases signed;exacts [S.f_pos i,S.g_pos i]
  have tp : 0<t := by exact_mod_cast (ht ▸ add_pos (pos 2) (pos 3) : (0:ℝ)<t)
  have lp : 0<l := by exact_mod_cast (hl ▸ mul_pos (pos 2) (pos 3) : (0:ℝ)<l)
  exact ⟨t.toNat,l.toNat,(by exact_mod_cast Int.toNat_of_nonneg tp.le : (t.toNat:ℝ)=t).trans ht,
    (by exact_mod_cast Int.toNat_of_nonneg lp.le : (l.toNat:ℝ)=l).trans hl⟩

/-- All eight integers in the ordinary short-pair calculation are
obtained from the two actual spectra and the common quadratic field. -/
theorem short_ordinary_integers (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C) (S : QuadraticSpectrumData sd e)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    (same : S.g 0*S.g 1=S.f 0*S.f 1) {z : ℕ} (zs : (z:ℝ)=S.g 0/S.f 0+S.f 0/S.g 0) :
    ∃ M T N B L H n : ℕ, (T:ℝ)=S.f 2+S.f 3 ∧ (M:ℝ)=S.f 2*S.f 3 ∧
      (H:ℝ)=S.g 2+S.g 3 ∧ (L:ℝ)=S.g 2*S.g 3 ∧
      (N:ℝ)=S.f 0*S.f 1 ∧ (B:ℝ)=S.g 0+S.g 1 ∧
      (n:ℝ)=S.f 0/S.f 1+S.f 1/S.f 0 ∧ IsSquare ((n^2-4)*(z^2-4)) ∧
      L∣N ∧ L∣H^2 ∧ IsSquare ((H^2-4*L)*(z^2-4)) := by
  obtain ⟨T,M,ts,tm⟩ := natural_complementary_pair sd e hu ns S false
  obtain ⟨H,L,hs,hl⟩ := natural_complementary_pair sd e hu ns S true
  change (H:ℝ)=S.g 2+S.g 3 at hs
  change (L:ℝ)=S.g 2*S.g 3 at hl
  obtain ⟨N,B,n,nn,bt,nt,nd⟩ := S.unit_traces sd e hu ns same zs
  have irr : ¬∃ q : ℚ,(q:ℝ)=S.g 2 := by
    rintro ⟨q,hq⟩
    apply quadratic_signed_complements_not_both_rational sd e hu ns degree S
    refine ⟨⟨q,hq⟩,(H:ℚ)-q,?_⟩
    push_cast
    linarith only [hs,hq]
  obtain ⟨_,_,_,_,_,hd,normDiv⟩ := S.signed_complement_arithmetic sd e hu ns irr hs hl
  let u := S.g 1/S.f 1
  have ueq : u=S.f 0/S.g 0 := (div_eq_div_iff (S.f_pos 1).ne' (S.g_pos 0).ne').mpr
    ((mul_comm _ _).trans same)
  obtain ⟨k,_,kp,_,kn,_,_,_,_,um,ui,uc⟩ := S.upper_quotient sd e hu ns
  have hk : k=1 := by
    rw [same] at kn
    have eq : (k:ℝ)=1 := mul_right_cancel₀ (mul_pos (S.f_pos 0) (S.f_pos 1)).ne'
      (by rw [one_mul];exact kn.symm)
    exact_mod_cast eq
  subst k
  have trace : u+(1:ℝ)/u=z := by rw [ueq,one_div_div,add_comm,zs]
  have disc := S.signed_discriminant_square sd e hu ns irr hs hl um ui uc
    (div_pos (S.g_pos 1) (S.f_pos 1)) (k:=1) (z:=z) (by simpa [u] using trace)
  exact ⟨M,T,N,B,L,H,n,ts,tm,hs,hl,nn,bt,nt,nd,normDiv N (nn.trans same.symm),hd,by simpa using disc⟩

/-- Theorem 7.12 in the unit-norm case with a short ordinary pair and
a long signed pair, expressed entirely in terms of the actual category. -/
theorem quadratic_ordinary_short_cutoff (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    (S : QuadraticSpectrumData sd e) (same : S.g 0*S.g 1=S.f 0*S.f 1)
    (short : S.f 2*S.f 3<100) (long : 100≤S.g 2*S.g 3) : fusionGlobalFPDim (C:=C) ℂ<1000 := by
  rw [←S.fp]
  by_contra! large
  obtain ⟨coarse⟩ := Papers.RankFour.quadraticCoarseData sd e hu ns S same long large
  have zs : (coarse.z:ℝ)=S.g 0/S.f 0+S.f 0/S.g 0 := by simpa only [one_div_div] using coarse.trace_eq.symm
  obtain ⟨M,T,N,B,L,H,n,ts,tm,hs,hl,norm,bt,nt,units,dvd,dnum,disc⟩ := short_ordinary_integers sd e hu ns S degree same zs
  have fs := reciprocal_sum_of_real_roots _ (read_ordinaryTensor sd e hu)
    (ordinaryTensor_associative e) S.f S.f_pos S.ordinary
  have gs := reciprocal_sum_of_real_roots _ (read_signedTensor sd e hu)
    (signedTensor_associative sd e) S.g S.g_pos S.signed
  have fp : 1<S.f 1 := by rw [S.fp',S.fp];exact globalFPDim_conjugate_gt_one sd e hu S.τ
  have smaller : S.g 0<S.f 0 := by rw [S.dim,S.fp];exact (conjugate_signed_dimension_bounds sd S.σ ns).2.2
  exact ShortOrdinary.dimension_exclusion S.f S.g S.f_pos S.g_pos fs gs large coarse.dimension_lt
    fp S.larger smaller ts tm (by exact_mod_cast (tm ▸ short : (M:ℝ)<100)) hs hl
    (by exact_mod_cast (hl ▸ long : (100:ℝ)≤L)) norm (norm.trans same.symm) bt nt zs
    coarse.z_lower coarse.z_upper units dvd dnum disc coarse.moment

end Papers.Rank4
