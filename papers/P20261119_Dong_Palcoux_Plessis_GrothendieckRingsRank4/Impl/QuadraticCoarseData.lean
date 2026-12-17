/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticBounds
public import CatLib.Classification.RankFour.QuadraticSpectrumData
public import CatLib.Classification.RankFour.QuadraticCoarseCutoff

/-! # Scalar constraints for the ordinary short complementary pair

The unit norm identifies the smaller quotient with the reciprocal of the
larger one. The unaveraged squared-twist bound limits their integral trace.
-/

@[expose] public section
namespace Papers.RankFour

open CategoryTheory CatLib CatLib.RankFour
open CatLib.SelfDualSphericalization CatLib.FusionCenter

/-- Bounds for the two distinguished roots recorded with the actual
ordinary and signed inverse-square moments. -/
structure QuadraticCoarseData (f g : Fin 4 → ℝ) where
  z : ℕ
  z_lower : 3 ≤ z
  z_upper : z ≤ 53
  trace_eq : g 0/f 0+1/(g 0/f 0)=z
  ratio_pos : 0<g 0/f 0
  ratio_lt : g 0/f 0<2/5
  dimension_lt : f 0<8000
  signed_order : g 1≤g 0
  moment : g 0*((∑ i,(1/f i)^2)+(∑ i,(1/g i)^2)-1)≤1+Real.sqrt (3*(g 0-1))

open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The ordinary and signed complementary products need not be related.
Only the signed complementary product enters the coarse comparison. -/
theorem quadraticCoarseData (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C) (S : QuadraticSpectrumData sd e)
    (equalNorm : S.g 0*S.g 1=S.f 0*S.f 1) (signedLong : 100≤S.g 2*S.g 3)
    (large : 1000≤S.f 0) : Nonempty (QuadraticCoarseData S.f S.g) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  let t := S.g 0/S.f 0
  let p := 1/S.f 0+1/S.f 1
  let q := 1/S.g 0+1/S.g 1
  let U := ∑ i,(1/S.f i)^2
  let V := ∑ i,(1/S.g i)^2
  let N := S.f 0*S.f 1
  have fsum := reciprocal_sum_of_real_roots _ (read_ordinaryTensor sd e hu)
    (ordinaryTensor_associative e) S.f S.f_pos S.ordinary
  have gsum := reciprocal_sum_of_real_roots _ (read_signedTensor sd e hu)
    (signedTensor_associative sd e) S.g S.g_pos S.signed
  simp only [Fin.sum_univ_four] at fsum gsum
  have mo : S.g 0*(U+V-1)≤1+Real.sqrt (3*(S.g 0-1)) := by
    rw [S.dim,show U=_ from (moment_of_roots _ _ S.f_pos S.ordinary).symm,
      show V=_ from (moment_of_roots _ _ S.g_pos S.signed).symm]
    exact casimir_second_moment sd e hu S.σ
  have ratio : t*S.f 0=S.g 0 := div_mul_cancel₀ _ (S.f_pos 0).ne'
  have tp : 0<t := div_pos (S.g_pos 0) (S.f_pos 0)
  have tl : t<1 := (div_lt_one (S.f_pos 0)).mpr (by
    rw [S.dim,S.fp]
    exact (conjugate_signed_dimension_bounds sd S.σ ns).2.2)
  have f1 : S.f 1=(S.τ (fusionGlobalFPDim (C:=C) ℂ:ℂ)).re := by rw [S.fp',S.fp]
  obtain ⟨_,_,_,⟨z,tr⟩,_⟩ := quadratic_codegree_ratio sd ns S.σ K S.τ S.pair
    (perron_mem_signedDimensionField sd) S.signed_mem
  rw [←S.fp,←S.dim,←S.dim'] at tr
  rw [←S.fp'] at tr
  have reciprocal : S.g 1/S.f 1=1/t := by
    dsimp [t]
    field_simp [(S.f_pos 0).ne',(S.f_pos 1).ne',(S.g_pos 0).ne']
    linarith only [equalNorm,mul_comm (S.g 0) (S.g 1)]
  have traceEq : t+1/t=(z:ℝ) := by simpa only [reciprocal] using tr
  have three : 3≤z := by
    have gt : 2<t+1/t := by
      apply (mul_lt_mul_iff_left₀ tp).mp
      rw [add_mul,div_mul_cancel₀ _ tp.ne']
      nlinarith only [sq_pos_of_pos (sub_pos.mpr tl)]
    rw [traceEq] at gt
    have zi : (2:ℤ)<z := by exact_mod_cast gt
    omega
  have cap : t<2/5 := by
    by_contra! ht
    have zmin : (3:ℝ)≤t+1/t := by rw [traceEq];exact_mod_cast three
    have bound := mul_le_mul_of_nonneg_right zmin tp.le
    rw [add_mul,div_mul_cancel₀ _ tp.ne'] at bound
    nlinarith only [bound, mul_nonneg (sub_nonneg.mpr ht) (show 0≤3-t-2/5 by linarith only [tl])]
  have norm_pos : 0<N := mul_pos (S.f_pos 0) (S.f_pos 1)
  have order : N≤(S.g 0)^2 := by
    change S.f 0*S.f 1≤_
    rw [←equalNorm,pow_two]
    exact mul_le_mul_of_nonneg_left S.larger (S.g_pos 0).le
  have norm_gt : S.f 0<N := by
    simpa only [N,mul_one] using
      mul_lt_mul_of_pos_left (show 1<S.f 1 by rw [f1];exact globalFPDim_conjugate_gt_one sd e hu S.τ) (S.f_pos 0)
  have pp : 0<p := add_pos (one_div_pos.mpr (S.f_pos 0)) (one_div_pos.mpr (S.f_pos 1))
  have pt : p≤1 := by dsimp only [p];linarith only [fsum,one_div_pos.mpr (S.f_pos 2),one_div_pos.mpr (S.f_pos 3)]
  have den : N*(p-1/S.f 0)=S.f 0 := by dsimp [N,p];field_simp [(S.f_pos 0).ne',(S.f_pos 1).ne'];ring
  have mass : q=t*p+(1-t^2)/S.g 0 := by
    have norm : S.g 1=(S.f 0*S.f 1)/S.g 0 := (eq_div_iff (S.g_pos 0).ne').mpr (by simpa [mul_comm] using equalNorm)
    dsimp only [q,t,p]
    rw [norm]
    field_simp [(S.f_pos 0).ne',(S.f_pos 1).ne',(S.g_pos 0).ne']
    ring
  have ordinary : p^2+(1-p)^2/2-2/N≤U := by
    have tail : 1-p=1/S.f 2+1/S.f 3 := by dsimp only [p];linarith only [fsum]
    rw [tail]
    dsimp only [p,N,U]
    rw [Fin.sum_univ_four,show 2/(S.f 0*S.f 1)=2*(1/S.f 0)*(1/S.f 1) by ring]
    nlinarith only [sq_nonneg (1/S.f 2-1/S.f 3)]
  have signed : V=pairMoment q-2/N-2/(S.g 2*S.g 3) := by
    have tail : 1-q=1/S.g 2+1/S.g 3 := by dsimp only [q];linarith only [gsum]
    dsimp only [N,V]
    rw [Fin.sum_univ_four,pairMoment,tail,←equalNorm]
    dsimp only [q]
    ring
  have budget := (quadratic_unit_norm_comparison (S.f 0) (S.g 0) N (S.g 2*S.g 3) p q t U V
    1000 1 (S.f_pos 0) (S.g_pos 0) norm_pos signedLong pp pt tp (by linarith only [cap]) ratio den
    mass signed ((le_div_iff₀ (S.g_pos 0)).mpr (by linarith only [mo,mul_comm (S.g 0) (U+V-1)]))
    large (by norm_num) (by simpa only [one_mul] using order)).1
  obtain ⟨cut,trCut⟩ := QuadraticCoarseCutoff.dimension_trace_lt (S.f 0) (S.g 0) t p N
    large tp cap ratio (norm_gt.le.trans order) norm_gt
    (by linarith only [ordinary,budget, div_pos (by norm_num : (0:ℝ)<2) norm_pos])
  rw [traceEq] at trCut
  have upper : z<54 := by exact_mod_cast trCut
  exact ⟨⟨z.toNat,by omega,by omega,traceEq.trans (by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0≤z)).symm),
    tp,cap,cut,S.larger,mo⟩⟩

end Papers.RankFour
