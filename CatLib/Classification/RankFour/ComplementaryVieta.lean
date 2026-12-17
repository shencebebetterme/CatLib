/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:35:46 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuadraticSpectrumData
public import CatLib.Classification.RankFour.CasimirDNumbers

/-! # The quadratic equations of the two complementary Casimir roots

Evaluating the integral Casimir polynomial at zero and one recovers the
two coefficients of its complementary quadratic. This works for both
tables without a separability condition on the first two codegrees.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField Polynomial
open scoped Polynomial Classical

private theorem integral_rat_to_int {x : ℝ} (integral : IsIntegral ℤ (x:ℂ)) {r : ℚ} (eq : (r:ℝ)=x) :
    ∃ t : ℤ,(t:ℝ)=x := by
  subst x
  have int : IsIntegral ℤ r := (isIntegral_algebraMap_iff (B:=ℂ)).mp (by exact_mod_cast integral)
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  exact ⟨t,by exact_mod_cast ht⟩

/-- Removing a pair with integral trace and norm leaves a pair with
integral trace and norm. -/
theorem complementary_vieta (P : Parameters) (f : Fin 4 → ℝ) (gt : ∀ i,1<f i)
    (int : ∀ i,IsIntegral ℤ (f i:ℂ))
    (poly : tensorCasimirPolynomial P.tensor=∏ i,(X-Polynomial.C (f i:ℂ)))
    {A B : ℤ} (sum : f 0+f 1=A) (prod : f 0*f 1=B) :
    ∃ t n : ℤ,(t:ℝ)=f 2+f 3 ∧ (n:ℝ)=f 2*f 3 := by
  let F := P.casimir.charpoly
  let value (a : ℤ) : ℤ := F.eval a
  have ev (a : ℤ) : (value a:ℝ)=(a-f 0)*(a-f 1)*(a-f 2)*(a-f 3) := by
    apply Complex.ofReal_injective
    have h := congrArg (fun q : ℂ[X] => q.eval (a:ℂ)) poly
    change (tensorCasimirPolynomial P.tensor).eval ((Int.castRingHom ℂ) a) =
      (∏ i,(X-Polynomial.C (f i:ℂ))).eval ((Int.castRingHom ℂ) a) at h
    rw [tensorCasimirPolynomial_parameters,eval_map,eval₂_at_apply,eval_prod,Fin.prod_univ_four] at h
    simpa [F,value] using h
  have p0 : (value 0:ℝ)=B*(f 2*f 3) := by
    rw [←prod];simpa [mul_assoc] using ev 0
  have bn : (B:ℝ)≠0 := prod ▸ mul_ne_zero (by linarith only [gt 0]) (by linarith only [gt 1])
  have zero : (((value 0:ℚ)/B:ℚ):ℝ)=f 2*f 3 := by push_cast;apply (div_eq_iff bn).mpr;rw [p0,mul_comm]
  have pp := integral_rat_to_int (by simpa using (int 2).mul (int 3)) zero
  obtain ⟨n,hn⟩ := pp
  let c : ℤ := 1-A+B
  have cv : (c:ℝ)=(1-f 0)*(1-f 1) := by dsimp [c];push_cast;rw [←sum,←prod];ring
  have cn : (c:ℝ)≠0 := cv ▸ mul_ne_zero (sub_ne_zero.mpr (gt 0).ne) (sub_ne_zero.mpr (gt 1).ne)
  have p1 : (value 1:ℝ)=(c:ℝ)*((1-f 2)*(1-f 3)) := by
    rw [cv,←mul_assoc];simpa only [Int.cast_one] using ev 1
  have rat : ((1+(n:ℚ)-(value 1:ℚ)/c:ℚ):ℝ)=f 2+f 3 := by
    push_cast
    rw [p1,hn,mul_div_cancel_left₀ _ cn]
    ring
  obtain ⟨t,ht⟩ := integral_rat_to_int (by simpa using (int 2).add (int 3)) rat
  exact ⟨t,n,ht,hn⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem QuadraticSpectrumData.vieta_of_spectrum (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (S : QuadraticSpectrumData sd e) (odd : Bool) :
    let f := if odd then S.g else S.f
    ∃ t n : ℤ,(t:ℝ)=f 2+f 3 ∧ (n:ℝ)=f 2*f 3 := by
  let f := if odd then S.g else S.f
  let T := if odd then signedTensor sd e else ordinaryTensor e
  have pos (i) : 0<f i := by cases odd;exacts [S.f_pos i,S.g_pos i]
  have roots : tensorCasimirPolynomial T=∏ i,(X-Polynomial.C (f i:ℂ)) := by cases odd;exacts [S.ordinary,S.signed]
  have read : (Parameters.read T).tensor=T := by cases odd;exacts [read_ordinaryTensor sd e hu,read_signedTensor sd e hu]
  have assoc : Associative T := by cases odd;exacts [ordinaryTensor_associative e,signedTensor_associative sd e]
  have mass := reciprocal_sum_of_real_roots T read assoc f pos roots
  rw [Fin.sum_univ_four] at mass
  have gt (i) : 1<f i := by
    by_contra! ne
    have one := one_le_one_div (pos i) ne
    fin_cases i
    all_goals first
      | change 1≤1/f 0 at one
      | change 1≤1/f 1 at one
      | change 1≤1/f 2 at one
      | change 1≤1/f 3 at one
    all_goals linarith only [one,mass,one_div_pos.mpr (pos 0),one_div_pos.mpr (pos 1),one_div_pos.mpr (pos 2),one_div_pos.mpr (pos 3)]
  have int (i) : IsIntegral ℤ (f i:ℂ) := by
    apply (casimir_root_isDNumber sd e hu ?_).1
    have rt : (tensorCasimirPolynomial T).eval (f i:ℂ)=0 := by
      rw [roots,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval_mul]
    cases odd
    exacts [mul_eq_zero_of_left rt _,mul_eq_zero_of_right _ rt]
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  have real {z : ℂ} (im : z.im=0) : (z.re:ℂ)=z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr im)
  have s0 : (S.g 0:ℂ)=S.σ (signedSquaredDimension sd) := by
    rw [S.dim];exact real (signed_dimension_perron_bound sd S.σ).1
  have s1 : (S.g 1:ℂ)=S.τ (S.σ (signedSquaredDimension sd)) := by
    rw [S.dim'];exact real (signed_dimension_perron_bound sd (S.σ.trans S.τ.toRatAlgEquiv)).1
  have mem : (f 0:ℂ)∈K := by
    cases odd
    · change (S.f 0:ℂ)∈K;rw [S.fp];exact perron_mem_signedDimensionField sd
    · change (S.g 0:ℂ)∈K;rw [s0];exact S.signed_mem
  have conj' : S.τ (f 0:ℂ)=(f 1:ℂ) := by
    cases odd
    · change S.τ (S.f 0:ℂ)=(S.f 1:ℂ)
      rw [S.fp',S.fp];exact (real (globalFPDim_conjugate_positive sd S.τ).2).symm
    · change S.τ (S.g 0:ℂ)=(S.g 1:ℂ);rw [s0,s1]
  obtain ⟨a,b,tr,nr⟩ := RankThree.quadratic_trace_norm_integers K S.pair mem (int 0)
  rw [conj'] at tr nr
  exact complementary_vieta (Parameters.read T) f gt int (by rw [read];exact roots)
    (by exact_mod_cast tr.symm) (by exact_mod_cast nr.symm)

/-- Vieta's relations in a nonspherical category. -/
theorem QuadraticSpectrumData.vieta (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (_ns : ¬AdmitsSphericalStructure C) (S : QuadraticSpectrumData sd e) (odd : Bool) :
    let f := if odd then S.g else S.f
    ∃ t n : ℤ,(t:ℝ)=f 2+f 3 ∧ (n:ℝ)=f 2*f 3 :=
  S.vieta_of_spectrum sd e hu odd

end CatLib.RankFour
