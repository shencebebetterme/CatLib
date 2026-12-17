/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:31:00 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuadraticRationalBounds
public import CatLib.Classification.RankFour.QuadraticSpectrumData
public import CatLib.Classification.RankFour.CasimirDNumbers

/-! # The complementary signed codegrees cannot both be rational above the cutoff -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField Polynomial CatLib.FusionCenter
open scoped Classical Polynomial
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Integer coordinates for a rational complementary codegree. The unit
and codegree-two possibilities have already been excluded. -/
private theorem integer_of_rational_root {x : ℝ} (gt : 1<x) (ne : x≠2)
    (int : IsIntegral ℤ (x:ℂ)) (rat : ∃ a : ℚ,(a:ℝ)=x) : ∃ n : ℕ,3≤n ∧ x=n := by
  obtain ⟨a,rfl⟩ := rat
  have ai : IsIntegral ℤ a := (isIntegral_algebraMap_iff (B:=ℂ)).mp (by exact_mod_cast int)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp ai
  change (m:ℚ)=a at hm
  subst a
  have lo : 1<m := by exact_mod_cast gt
  have neq : m≠2 := by exact_mod_cast ne
  refine ⟨m.toNat,by omega,?_⟩
  exact_mod_cast (Int.toNat_of_nonneg (show 0≤m by omega)).symm

/-- Given the genuine conjugate-pair labeling, even a repeated rational
codegree is impossible above the cutoff. The characters themselves may
take values in a quadratic extension. -/
theorem QuadraticSpectrumData.cutoff_of_rational_signed_complements (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (S : QuadraticSpectrumData sd e) (noTwo : ∀ i,S.g i≠2)
    (rat2 : ∃ q : ℚ,(q:ℝ)=S.g 2) (rat3 : ∃ q : ℚ,(q:ℝ)=S.g 3) : fusionGlobalFPDim (C:=C) ℂ<1000 := by
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  let D := fusionGlobalFPDim (C:=C) ℂ
  let D' := (S.τ (D:ℂ)).re
  let E := (S.σ (signedSquaredDimension sd)).re
  let e' := (S.τ (S.σ (signedSquaredDimension sd))).re
  let u := e'/D'
  have dp : 0<D' := (globalFPDim_conjugate_positive sd S.τ).1
  have ep : 0<e' := (conjugate_signed_dimension_bounds sd (S.σ.trans S.τ.toRatAlgEquiv) ns).2.1
  have real {z : ℂ} (h : z.im=0) : (z.re:ℂ)=z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)
  have dr : (D':ℂ)=S.τ (D:ℂ) := real (globalFPDim_conjugate_positive sd S.τ).2
  have er : (E:ℂ)=S.σ (signedSquaredDimension sd) := real (conjugate_signed_dimension_bounds sd S.σ ns).1
  have er' : (e':ℂ)=S.τ (S.σ (signedSquaredDimension sd)) :=
    real (conjugate_signed_dimension_bounds sd (S.σ.trans S.τ.toRatAlgEquiv) ns).1
  have Dmem : (D:ℂ)∈K := perron_mem_signedDimensionField sd
  have gs := reciprocal_sum_of_real_roots _ (read_signedTensor sd e hu) (signedTensor_associative sd e) S.g S.g_pos S.signed
  rw [Fin.sum_univ_four] at gs
  have full (i : Fin 4) :
      (tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e)).eval (S.g i:ℂ)=0 := by
    rw [eval_mul,S.signed,eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  have size (i : Fin 4) (mass : 1/S.g i<1) : 1<S.g i := by
    by_contra! le
    exact (one_le_one_div (S.g_pos i) le).not_gt mass
  have small2 : 1/S.g 2<1 := by linarith only [gs,one_div_pos.mpr (S.g_pos 0),one_div_pos.mpr (S.g_pos 1),one_div_pos.mpr (S.g_pos 3)]
  have small3 : 1/S.g 3<1 := by linarith only [gs,one_div_pos.mpr (S.g_pos 0),one_div_pos.mpr (S.g_pos 1),one_div_pos.mpr (S.g_pos 2)]
  obtain ⟨g,gl,hg⟩ := integer_of_rational_root (size 2 small2) (noTwo 2)
    (casimir_root_isDNumber sd e hu (full 2)).1 rat2
  obtain ⟨h,hl,hh⟩ := integer_of_rational_root (size 3 small3) (noTwo 3)
    (casimir_root_isDNumber sd e hu (full 3)).1 rat3
  have order : e'≤E := by simpa only [S.dim,S.dim'] using S.larger
  obtain ⟨k,kp,_,low,hi,upper,ui,⟨z,tr⟩,_⟩ := quadratic_upper_root_comparison sd ns e hu S.σ K S.τ S.pair
    Dmem S.signed_mem order
  have ucast : (u:ℂ)=S.τ ((E:ℂ)/(D:ℂ)) := by rw [map_div₀,er,←dr,←er'];exact Complex.ofReal_div ..
  have base := K.div_mem (er ▸ S.signed_mem) Dmem
  have um : (u:ℂ)∈K := ucast ▸ (trace_conjugate S.pair base).1
  have uc : S.τ (u:ℂ)=(k:ℂ)/(u:ℂ) := by
    have eq : (k:ℝ)/u=E/D := by change u=(k:ℝ)*D/E at upper;rw [upper];field_simp
    rw [ucast,(trace_conjugate S.pair base).2,←ucast];exact_mod_cast eq.symm
  let U := (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
  let V := (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re
  have moment (t : SignedTensor) (f : Fin 4 → ℝ) (p : ∀ i,0<f i)
      (poly : tensorCasimirPolynomial t=∏ i,(X-Polynomial.C (f i:ℂ))) :
      (reciprocalSquareMoment (tensorCasimirPolynomial t)).re=∑ i,(1/f i)^2 := by
    rw [poly,reciprocalSquareMoment_roots _ (fun i => by exact_mod_cast (p i).ne')]
    rw [←Complex.ofReal_re (∑ i,(1/f i)^2)];simp [one_div]
  have fo := moment _ _ S.f_pos S.ordinary
  have so := moment _ _ S.g_pos S.signed
  change U=_ at fo
  change V=_ at so
  have ord : (u/e')^2≤U := by
    have ratio : u/e'=1/D' := by change (e'/D')/e'=1/D';field_simp
    rw [ratio,fo,←show S.f 1=D' from S.fp'.trans (by rw [S.fp])]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (1/S.f i)) (Finset.mem_univ 1)
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (CategoryTheory.Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center (Cover sd)))
  apply rational_complement_cutoff S.pair (er ▸ S.signed_mem) (by rw [er,er']) _ um ui uc ep order
    kp low hi upper tr gl hl _ ord _ (casimir_second_moment sd e hu S.σ)
  · rintro rfl
    have v := casimir_root_quotient_integral sd e (z:=(S.g 2:ℂ)) (by exact_mod_cast (S.g_pos 2).ne') (full 2)
    rw [hg] at v
    rw [er]
    simpa [map_ofNat] using v.map (S.σ.toAlgHom.restrictScalars ℤ)
  · rw [S.dim,S.dim',hg,hh] at gs
    linarith only [gs]
  · change _≤V
    rw [so,Fin.sum_univ_four,S.dim',hg,hh]
    linarith only [sq_nonneg (1/S.g 0)]

end CatLib.RankFour
