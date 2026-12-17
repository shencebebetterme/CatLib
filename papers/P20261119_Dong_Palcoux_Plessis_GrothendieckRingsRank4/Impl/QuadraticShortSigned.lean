/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuadraticShortNumerics
public import CatLib.Classification.RankFour.ShortQuadraticSpectra
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticComplements

/-! # The rank-four cutoff for a short signed quadratic pair -/

@[expose] public section
noncomputable section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization IntermediateField
open scoped IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- In a nonspherical category with quadratic Perron field, a short
complementary pair of signed codegrees forces global dimension below 1000. -/
theorem quadratic_signed_short_cutoff (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    (S : QuadraticSpectrumData sd e) (short : S.g 2*S.g 3<100) :
    fusionGlobalFPDim (C:=C) ℂ < 1000 := by
  rw [←S.fp]
  by_contra! large
  obtain ⟨t,l,ht,hl⟩ := S.vieta sd e hu ns true
  change (t:ℝ)=S.g 2+S.g 3 at ht
  change (l:ℝ)=S.g 2*S.g 3 at hl
  have tp : 0<t := by exact_mod_cast (ht ▸ add_pos (S.g_pos 2) (S.g_pos 3) : (0:ℝ)<t)
  have lp : 0<l := by exact_mod_cast (hl ▸ mul_pos (S.g_pos 2) (S.g_pos 3) : (0:ℝ)<l)
  let T := t.toNat
  let L := l.toNat
  have sum : (T:ℝ)=S.g 2+S.g 3 := (by exact_mod_cast Int.toNat_of_nonneg tp.le : (T:ℝ)=t).trans ht
  have prod : (L:ℝ)=S.g 2*S.g 3 := (by exact_mod_cast Int.toNat_of_nonneg lp.le : (L:ℝ)=l).trans hl
  have irr : ¬∃ q : ℚ,(q:ℝ)=S.g 2 := by
    rintro ⟨q,hq⟩
    apply quadratic_signed_complements_not_both_rational sd e hu ns degree S
    refine ⟨⟨q,hq⟩,t-q,?_⟩
    push_cast
    linarith only [hq,ht]
  obtain ⟨_,_,_,_,_,dv,_⟩ := S.signed_complement_arithmetic sd e hu ns irr sum prod
  have di := quadratic_pair_discriminant sum prod (S.complement_conjugate sd e hu ns true irr).2.2 irr
  have lpR := mul_pos (S.g_pos 2) (S.g_pos 3)
  have tratio : (T:ℝ)/L=1/S.g 2+1/S.g 3 := by
    rw [sum,prod];field_simp [(S.g_pos 2).ne',(S.g_pos 3).ne'];ring
  have gsum := reciprocal_sum_of_real_roots _ (read_signedTensor sd e hu)
    (signedTensor_associative sd e) S.g S.g_pos S.signed
  rw [Fin.sum_univ_four] at gsum
  have mass : 1/S.g 1+1/S.g 0=1-(T:ℝ)/L := by rw [tratio];linarith only [gsum]
  have tl : T<L := by
    have pos : 0<(L:ℝ) := prod ▸ lpR
    have less : (T:ℝ)/L<1 := by linarith only [mass,one_div_pos.mpr (S.g_pos 1),one_div_pos.mpr (S.g_pos 0)]
    exact_mod_cast (div_lt_one pos).mp less
  let u := S.g 1/S.f 1
  obtain ⟨k,z,kp,kz,_,ku,ue,ratio,trace,um,ui,uc⟩ := S.upper_quotient sd e hu ns
  have up : 0<u := div_pos (S.g_pos 1) (S.f_pos 1)
  have matchDisc := S.signed_discriminant_square sd e hu ns irr sum prod um ui uc up trace
  have five (hk : k=1) (hz : z=3) : 5∣T := by
    apply S.five_dvd_short_signed_trace sd e hu ns irr large short sum prod um ui _ up
    · simpa [hk,hz] using trace
    · simpa [hk] using uc
  obtain ⟨U,V,lowerU,lowerV,budget⟩ := S.moment_bounds sd e hu sum prod
  exact quadratic_short_signed_exclusion L T k z (S.f 0) (S.g 0) (S.g 1) u U V (by dsimp [T];omega)
    tl (by exact_mod_cast (prod ▸ short : (L:ℝ)<100)) di.1 dv di.2 kp kz matchDisc five large
    ku ue S.larger trace ratio mass lowerU lowerV budget

end Papers.Rank4
