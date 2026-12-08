module

public import CatLib.Classification.RankFour.PairedCharacterFrame
public import CatLib.Classification.RankFour.PositivePerronRestriction
public import CatLib.Classification.RankFour.QuadraticSpectrumData
public import CatLib.Classification.RankFour.QuadraticOrbitData
public import CatLib.NumberTheory.PositiveTrace

/-! # Exclusion of rational complementary signed codegrees in the quadratic case

The Perron constituent has positive values at every signed embedding.
Averaging the complementary contributions in its unit coefficient gives
Tr(1/D) ≤ Tr(1/E). The quadratic norm comparison gives the opposite strict
inequality. This covers coincident formal codegrees as well.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization Parameters Matrix IntermediateField Polynomial
open scoped Classical Matrix IntermediateField
set_option backward.isDefEq.respectTransparency false

private theorem quadratic_move_trace {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {τ : ℂ ≃+* ℂ} (pair : ∀ z : K,((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧
      ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z) (z : K) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (σ (z:ℂ)=(z:ℂ) ∨ σ (z:ℂ)=τ z) ∧
      σ (z:ℂ)+τ (σ (z:ℂ))=((Algebra.trace ℚ K z:ℚ):ℂ) := by
  have st := congrArg σ (pair z).1
  have pt := congrArg σ (pair z).2
  simp only [map_ratCast,map_mul,map_add] at st pt
  rw [(pair z).1] at st
  rw [(pair z).2] at pt
  have roots : (σ (z:ℂ)-(z:ℂ))*(σ (z:ℂ)-τ z)=0 := by linear_combination pt - σ (z:ℂ)*st
  have alt := (mul_eq_zero.mp roots).imp sub_eq_zero.mp sub_eq_zero.mp
  refine ⟨alt,?_⟩
  rw [(pair z).1]
  rcases alt with h|h
  · rw [h]
  · rw [h,(trace_conjugate pair z.2).2,add_comm]

private theorem rational_remaining {x y : Fin 4 → ℝ} (x0 : x 0=y 0) (x1 : x 1=y 1)
    (same : (∏ i,(X-C (x i:ℂ)))=∏ i,(X-C (y i:ℂ)))
    (r : ∃ q : ℚ,(q:ℝ)=y 2) (t : ∃ q : ℚ,(q:ℝ)=y 3) :
    (∃ q : ℚ,(q:ℝ)=x 2) ∧ (∃ q : ℚ,(q:ℝ)=x 3) := by
  have tail : (X-C (x 2:ℂ))*(X-C (x 3:ℂ))=(X-C (y 2:ℂ))*(X-C (y 3:ℂ)) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (y 1:ℂ))
    apply mul_left_cancel₀ (X_sub_C_ne_zero (y 0:ℂ))
    simpa [Fin.prod_univ_four,x0,x1,mul_assoc] using same
  have rat (v : ℝ) (h : v=x 2 ∨ v=x 3) : ∃ q : ℚ,(q:ℝ)=v := by
    have atv := congrArg (Polynomial.eval (v:ℂ)) tail
    have z : ((v:ℂ)-(y 2:ℂ))*((v:ℂ)-(y 3:ℂ))=0 := by rcases h with h|h <;> simpa [h] using atv.symm
    rcases mul_eq_zero.mp z with z|z
    · rwa [Complex.ofReal_injective (sub_eq_zero.mp z)]
    · rwa [Complex.ofReal_injective (sub_eq_zero.mp z)]
  exact ⟨rat _ (Or.inl rfl),rat _ (Or.inr rfl)⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Equation (3.2) for the signed Perron restriction, after the two
dimension rows have been removed. -/
private theorem paired_trace_bound (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (S : QuadraticSpectrumData sd e)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    (r : ∃ q : ℚ,(q:ℝ)=S.g 2) (t : ∃ q : ℚ,(q:ℝ)=S.g 3) :
    1/S.f 0+1/S.f 1 ≤ 1/S.g 0+1/S.g 1 := by
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
  let E := signedSquaredDimension sd
  let σ := S.σ
  let τ := S.τ
  let a (i : Fin 4) := positiveLiftDimension sd (e i)
  let P := Parameters.read (signedTensor sd e)
  have st : P.tensor=signedTensor sd e := read_signedTensor sd e hu
  have dm : D∈K := perron_mem_signedDimensionField sd
  have mass : ∑ i,a i^2=E := e.sum_comp (fun i => positiveLiftDimension sd i^2)
  have char : P.IsCharacter a := ⟨by simp [a,hu,positiveLiftDimension_unit],fun i j => by
    rw [st]; exact (positiveLiftDimension_mul sd (e i) (e j)).trans (e.sum_comp _).symm⟩
  have mapped {b : Fin 4 → ℂ} (ch : P.IsCharacter b) (g : ℂ ≃+* ℂ) :
      P.IsCharacter (g ∘ b) := ⟨by simp [ch.1],fun i j => by simpa using congrArg g (ch.2 i j)⟩
  have move : τ D≠D := by
    intro eq
    have tr := (S.pair ⟨D,dm⟩).1
    change _=D+τ D at tr
    rw [eq] at tr
    have rat : ((Algebra.trace ℚ K ⟨D,dm⟩/2:ℚ):ℂ)=D := by push_cast;linear_combination tr / 2
    have bot : ℚ⟮D⟯=⊥ := adjoin_simple_eq_bot_iff.mpr ⟨_,rat⟩
    change Module.finrank ℚ ℚ⟮D⟯=2 at deg
    rw [bot,IntermediateField.finrank_bot] at deg
    contradiction
  have distinct : σ ∘ a≠τ ∘ (σ ∘ a) := by
    intro eq
    let L := (σ.trans τ.toRatAlgEquiv).toLinearMap-σ.toLinearMap
    have incl : K.toSubalgebra.toSubmodule≤L.ker := by
      rw [signedDimensionField_span,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective i
      exact sub_eq_zero.mpr (congrFun eq i).symm
    have h : τ (σ D)=σ D := sub_eq_zero.mp (show τ (σ D)-σ D=0 from incl dm)
    rcases (quadratic_move_trace S.pair ⟨D,dm⟩ σ).1 with hD|hD
    · change σ D=D at hD; rw [hD] at h; exact move h
    · rw [hD] at h; exact move (τ.injective h)
  obtain ⟨R,h1⟩ := P.paired_real_frame (by rw [st];exact signedTensor_associative sd e)
    (mapped char σ.toRingEquiv) (mapped (mapped char σ.toRingEquiv) τ) distinct
  have h0 (i) : (R.row 0 i:ℂ)=σ (a i) := by rw [R.first];exact (mapped char σ.toRingEquiv).real i
  have h1' (i) : (R.row 1 i:ℂ)=τ (σ (a i)) := h1 i
  have d0 : (R.degree 0:ℂ)=σ E := by simp only [RealCharacterFrame.degree,Complex.ofReal_sum,Complex.ofReal_pow,h0,←map_pow,←map_sum,mass]
  have d1 : (R.degree 1:ℂ)=τ (σ E) := by simp only [RealCharacterFrame.degree,Complex.ofReal_sum,Complex.ofReal_pow,h1',←map_pow,←map_sum,mass]
  have deg0 : R.degree 0=S.g 0 := (congrArg Complex.re d0).trans S.dim.symm
  have deg1 : R.degree 1=S.g 1 := (congrArg Complex.re d1).trans S.dim'.symm
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := rational_remaining deg0 deg1
    (R.casimirPolynomial.symm.trans (st ▸ S.signed)) r t
  obtain ⟨w,w0,wv,wp⟩ := perron_signed_restriction_positive sd e hu
  let v (i : Fin 4) := ∑ j,(w j:ℝ)*R.row i j
  have v0 : (v 0:ℂ)=σ (E/D) := by
    rw [←wv];simp [v,h0,a]
  have v1 : (v 1:ℂ)=τ (σ (E/D)) := by
    rw [←wv];simp [v,h1',a]
  have eval (i) : (v i:ℂ)=∑ j,(w j:ℂ)*(R.row i j:ℂ) := by simp [v]
  have wsum : ∑ i,v i/R.degree i=1 := by
    have col j : (∑ i,R.row i j/R.degree i)=if j=0 then 1 else 0 := by
      simpa only [(fun i => (R.character i).1),mul_one] using R.column_pair j 0
    simp only [v,Finset.sum_div,mul_div_assoc]
    rw [Finset.sum_comm]
    simp [←Finset.mul_sum,col,w0]
  have ssum : ∑ i,1/R.degree i=1 := by simpa only [(fun i => (R.character i).1),mul_one,ite_true] using R.column_pair 0 0
  let s := Algebra.trace ℚ K (⟨D⁻¹,K.inv_mem dm⟩ : K)
  have pair0 : ((v 0:ℂ)/(R.degree 0:ℂ)+(v 1:ℂ)/(R.degree 1:ℂ))=(s:ℂ) := by
    rw [v0,v1,d0,d1]
    have ne : E≠0 := fun h => (Complex.ofReal_ne_zero.mpr (R.degree_pos 0).ne') (by simp [d0,h])
    have val := (quadratic_move_trace S.pair ⟨D⁻¹,K.inv_mem dm⟩ σ).2
    change σ D⁻¹+τ (σ D⁻¹)=(s:ℂ) at val
    simpa only [←map_div₀,show E/D/E=D⁻¹ by field_simp [ne]] using val
  have sreal : 1/S.f 0+1/S.f 1=(s:ℝ) := by
    have h := (S.pair ⟨D⁻¹,K.inv_mem dm⟩).1
    change (s:ℂ)=D⁻¹+τ D⁻¹ at h
    have dr : (S.f 1:ℂ)=τ D := by
      rw [S.fp',S.fp]
      exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (globalFPDim_conjugate_positive sd τ).2)
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,one_div,Complex.ofReal_inv,dr,S.fp,Complex.ofReal_ratCast,h,map_inv₀,D]
  have ch (i) : P.IsCharacter (fun j => (R.row i j:ℂ)) := by
    refine ⟨?_,fun a b => ?_⟩
    · change (R.row i 0:ℂ)=1
      exact_mod_cast (R.character i).1
    · change (R.row i a:ℂ)*R.row i b=∑ l,(P.tensor a b l:ℂ)*R.row i l
      exact_mod_cast (R.character i).2 a b
  have vp (i) (g : ℂ ≃ₐ[ℚ] ℂ) : ∃ x : ℝ,0<x ∧ g (v i:ℂ)=(x:ℂ) := by
    rw [eval,map_sum]
    simpa only [Function.comp_apply,map_mul,map_intCast,AlgEquiv.coe_toRingEquiv] using wp _ (mapped (ch i) g.toRingEquiv)
  have vi (i) : IsIntegral ℤ (v i:ℂ) := (eval i).symm ▸ IsIntegral.sum _ (fun j _ =>
    (isIntegral_algebraMap (x:=w j)).mul ((ch i).integral j))
  have hk' : (k:ℂ)=(R.degree 2:ℂ) := by exact_mod_cast hk
  have hl' : (l:ℂ)=(R.degree 3:ℂ) := by exact_mod_cast hl
  have wl : (v 0/R.degree 0+v 1/R.degree 1)=(s:ℝ) := by exact_mod_cast pair0
  rw [Fin.sum_univ_four] at wsum ssum
  have bound := rational_weighted_positive_pair _ _ (vi 2) (vi 3) (vp 2) (vp 3)
    k⁻¹ l⁻¹ (1-s) (inv_pos.mpr (by exact_mod_cast (R.degree_pos 2).trans_eq hk.symm))
    (inv_pos.mpr (by exact_mod_cast (R.degree_pos 3).trans_eq hl.symm)) (by
      push_cast
      rw [hk',hl']
      exact_mod_cast (show (R.degree 2)⁻¹*v 2+(R.degree 3)⁻¹*v 3=1-(s:ℝ) by
        simp only [←div_eq_inv_mul]; linarith only [wsum,wl]))
  have br : (R.degree 2)⁻¹+(R.degree 3)⁻¹≤1-(s:ℝ) := by rw [←hk,←hl];exact_mod_cast bound
  rw [sreal,←deg0,←deg1];simp only [one_div] at ssum ⊢;linarith only [ssum,br]

/-- No pair of rational complementary signed codegrees is compatible with
a nonspherical quadratic configuration. The dimension comparison precedes
any finite census or conductor estimate. -/
theorem QuadraticSpectrumData.rational_complements_excluded (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    (S : QuadraticSpectrumData sd e) :
    ¬((∃ q : ℚ,(q:ℝ)=S.g 2) ∧ (∃ q : ℚ,(q:ℝ)=S.g 3)) := by
  rintro ⟨r,t⟩
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  obtain ⟨k,hk,_,_,_,_,_,_,strict⟩ := quadratic_upper_root_comparison sd ns e hu S.σ K S.τ
    S.pair (perron_mem_signedDimensionField sd) S.signed_mem (S.dim' ▸ S.dim ▸ S.larger)
  have bound := paired_trace_bound sd e hu S degree r t
  have strict' : k*(1/S.g 0+1/S.g 1)<1/S.f 0+1/S.f 1+(k-1)/S.f 0 := by
    simpa only [S.dim,S.dim',S.fp',S.fp] using strict
  have one : (1:ℝ)≤k := by exact_mod_cast hk
  have compare := mul_le_mul_of_nonneg_left bound (show (0:ℝ)≤k by positivity)
  have cancel : (k:ℝ)*(1/S.f 0)=1/S.f 0+(k-1)/S.f 0 := by ring
  nlinarith only [strict',compare,cancel,mul_nonneg (sub_nonneg.mpr one) (one_div_pos.mpr (S.f_pos 1)).le]

end CatLib.RankFour
