/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:50:22 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuadraticOrbitArithmetic

/-! # Integer trace data for the ordinary short-pair branch

The Perron dimension and its conjugate generate the same ideal of algebraic
integers. Their quotient is therefore a unit. When the two dimension norms
agree, the signed-to-ordinary quotient is a second unit in the same
quadratic field. The product of the two trace discriminants is a square.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField Polynomial
open scoped Polynomial
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem natural_of_positive_int {r : ℝ} (pos : 0<r) {b : ℤ} (val : (b:ℂ)=(r:ℂ)) :
    ∃ n : ℕ,(n:ℝ)=r := by
  have re : (b:ℝ)=r := by exact_mod_cast val
  have p : 0<b := by exact_mod_cast (re ▸ pos : (0:ℝ)<b)
  exact ⟨b.toNat,(by exact_mod_cast Int.toNat_of_nonneg p.le : (b.toNat:ℝ)=b).trans re⟩

/-- The unit norm branch has integral absolute norm, signed trace and
Perron ratio trace. The two ratio traces have matching discriminants. -/
theorem QuadraticSpectrumData.unit_traces (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C) (S : QuadraticSpectrumData sd e)
    (same : S.g 0*S.g 1=S.f 0*S.f 1) {z : ℕ} (zsum : (z:ℝ)=S.g 0/S.f 0+S.f 0/S.g 0) :
    ∃ N B n : ℕ,(N:ℝ)=S.f 0*S.f 1 ∧ (B:ℝ)=S.g 0+S.g 1 ∧
      (n:ℝ)=S.f 0/S.f 1+S.f 1/S.f 0 ∧ IsSquare ((n^2-4)*(z^2-4) : ℕ) := by
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  let D : ℂ := S.f 0
  let E : ℂ := S.g 0
  have real {x : ℂ} (h : x.im=0) : (x.re:ℂ)=x := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)
  have er : E=S.σ (signedSquaredDimension sd) := by
    dsimp [E];rw [S.dim];exact real (conjugate_signed_dimension_bounds sd S.σ ns).1
  have em : E∈K := er ▸ S.signed_mem
  have dm : D∈K := by change (S.f 0:ℂ)∈K;rw [S.fp];exact perron_mem_signedDimensionField sd
  have dc : S.τ D=(S.f 1:ℂ) := by
    dsimp only [D];rw [S.fp',S.fp];exact (real (globalFPDim_conjugate_positive sd S.τ).2).symm
  have ec : S.τ E=(S.g 1:ℂ) := by
    rw [er,S.dim'];exact (real (conjugate_signed_dimension_bounds sd (S.σ.trans S.τ.toRatAlgEquiv) ns).1).symm
  have droot := casimir_root_isDNumber sd e hu (y:=D) (by
    rw [eval_mul,S.ordinary,eval_prod]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [D])) _)
  have ei := (casimir_root_isDNumber sd e hu (y:=E) (by
    rw [eval_mul,S.signed,eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [E])))).1
  obtain ⟨_,v,_,hv⟩ := RankThree.quadratic_trace_norm_integers K S.pair dm droot.1
  obtain ⟨w,_,hw,_⟩ := RankThree.quadratic_trace_norm_integers K S.pair em ei
  rw [dc] at hv
  rw [ec] at hw
  obtain ⟨N,hN⟩ := natural_of_positive_int (mul_pos (S.f_pos 0) (S.f_pos 1)) (by simpa [D] using hv)
  obtain ⟨B,hB⟩ := natural_of_positive_int (add_pos (S.g_pos 0) (S.g_pos 1)) (by simpa [E] using hw)
  let x := D/S.τ D
  let y := E/D
  have xi : IsIntegral ℤ x := (isDNumber_iff_integral_ratios droot.1).mp droot S.τ.toRatAlgEquiv
  have yi : IsIntegral ℤ y := by
    dsimp only [y,D];rw [er,S.fp];exact conjugate_perron_quotient sd S.σ
  have xm := K.div_mem dm (trace_conjugate S.pair dm).1
  have ym := K.div_mem em dm
  have xc : S.τ x=S.τ D/D := by dsimp only [x];rw [map_div₀,(trace_conjugate S.pair dm).2]
  have dn : D ≠ 0 := by dsimp only [D];exact_mod_cast (S.f_pos 0).ne'
  have en : E ≠ 0 := by dsimp only [E];exact_mod_cast (S.g_pos 0).ne'
  have cn : S.τ D ≠ 0 := (_root_.map_ne_zero S.τ).mpr dn
  have yn : S.τ y=D/E := by
    dsimp only [y];rw [map_div₀,ec,dc]
    apply (div_eq_div_iff (dc ▸ cn) en).mpr
    dsimp only [D,E]
    exact_mod_cast (show S.g 1*S.g 0=S.f 0*S.f 1 by rw [mul_comm,same])
  obtain ⟨a,_,ha,_⟩ := RankThree.quadratic_trace_norm_integers K S.pair xm xi
  change (a:ℂ)=x+S.τ x at ha
  have eq := ha
  rw [xc,show x=D/S.τ D from rfl,dc] at eq
  obtain ⟨n,hn⟩ := natural_of_positive_int
    (add_pos (div_pos (S.f_pos 0) (S.f_pos 1)) (div_pos (S.f_pos 1) (S.f_pos 0))) (by simpa [D] using eq)
  have tx : (n:ℂ)=x+S.τ x := by
    rw [xc,show x=D/S.τ D from rfl,dc];dsimp only [D];exact_mod_cast hn
  have ty : (z:ℂ)=y+S.τ y := by rw [yn];dsimp only [y,E,D];exact_mod_cast zsum
  have nx : (1:ℂ)=x*S.τ x := by rw [xc];dsimp only [x];field_simp
  have ny : (1:ℂ)=y*S.τ y := by rw [yn];dsimp only [y];field_simp
  obtain ⟨b,hb⟩ := quadratic_discriminant_product S.pair (x:=x) (y:=y) xm ym xi yi (T:=(n:ℤ)) (L:=1)
    (z:=(z:ℤ)) (k:=1) (by exact_mod_cast tx) (by exact_mod_cast nx) (by exact_mod_cast ty) (by exact_mod_cast ny)
  have two {r s : ℝ} (rp : 0<r) (sp : 0<s) : 2≤r/s+s/r := by
    field_simp [rp,sp];nlinarith only [sq_nonneg (r-s)]
  have nl : 2 ≤ n := by exact_mod_cast (hn ▸ two (S.f_pos 0) (S.f_pos 1) : (2:ℝ)≤n)
  have zl : 2 ≤ z := by exact_mod_cast (zsum ▸ two (S.g_pos 0) (S.f_pos 0) : (2:ℝ)≤z)
  have nd : 4 ≤ n^2 := by nlinarith only [Nat.mul_le_mul nl nl]
  have zd : 4 ≤ z^2 := by nlinarith only [Nat.mul_le_mul zl zl]
  refine ⟨N,B,n,hN,hB,hn,Int.isSquare_natCast_iff.mp ⟨b,?_⟩⟩
  push_cast [Nat.cast_sub nd,Nat.cast_sub zd]
  simpa [sq] using hb.symm

end CatLib.RankFour
