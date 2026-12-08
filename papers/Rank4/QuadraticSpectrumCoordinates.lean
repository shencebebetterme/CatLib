module

public import papers.Rank4.QuadraticConductorPairs
public import CatLib.Classification.RankFour.QuadraticGaloisPairing
public import CatLib.Classification.RankFour.ShortQuadraticSpectra
public import CatLib.FusionCategory.Dimension.SphericalPerron

/-! # The ordinary and signed quadratic spectra in fundamental discriminant coordinates -/
@[expose] public section
noncomputable section
namespace Papers.Rank4.QuadraticConductor
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization IntermediateField Polynomial
open scoped Classical IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {sd : SelfDualSimples C} {e : Fin 4 ≃ SimpleClass C} (S : QuadraticSpectrumData sd e)

/-- The ordinary and signed Casimir roots are integral d-numbers in the
common quadratic field, independently of their multiplicities. -/
theorem spectrum_root_arithmetic (hu : e 0=fusionUnitClass ℂ) (i : Fin 4) (odd : Bool) :
    let z : ℂ := if odd then S.g i else S.f i
    z∈signedDimensionField sd ∧ IsDNumber z := by
  intro z
  have rt : (tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e)).eval z=0 := by
    rw [eval_mul]
    cases odd
    · apply mul_eq_zero_of_left
      rw [S.ordinary,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z])
    · apply mul_eq_zero_of_right
      rw [S.signed,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z])
  have nz : z≠0 := by
    cases odd
    · change (S.f i:ℂ)≠0;exact_mod_cast (S.f_pos i).ne'
    · change (S.g i:ℂ)≠0;exact_mod_cast (S.g_pos i).ne'
  exact ⟨casimir_root_mem_signed_field sd e nz rt,casimir_root_isDNumber sd e hu rt⟩

/-- The nontrivial embedding interchanges the first two ordinary and signed
roots. On the ordinary side the distinguished root is strictly larger. -/
theorem spectrum_conjugates (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2) :
    S.τ (S.f 0:ℂ)=(S.f 1:ℂ) ∧ S.τ (S.g 0:ℂ)=(S.g 1:ℂ) ∧ S.f 1<S.f 0 ∧
    ¬∃ q : ℚ,(q:ℝ)=S.f 0 := by
  have real {z : ℂ} (im : z.im=0) : (z.re:ℂ)=z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr im)
  have fc : S.τ (S.f 0:ℂ)=(S.f 1:ℂ) := by rw [S.fp',S.fp];exact (real (globalFPDim_conjugate_positive sd S.τ).2).symm
  have sc (σ : ℂ ≃ₐ[ℚ] ℂ) : ((σ (signedSquaredDimension sd)).re:ℂ)=σ (signedSquaredDimension sd) :=
    real (conjugate_signed_dimension_bounds sd σ ns).1
  have gc : S.τ (S.g 0:ℂ)=(S.g 1:ℂ) := by rw [S.dim,S.dim',sc S.σ];exact (sc (S.σ.trans S.τ.toRatAlgEquiv)).symm
  have irr : ¬∃ q : ℚ,(q:ℝ)=S.f 0 := by
    rintro ⟨q,hq⟩
    have rat : (q:ℂ)=(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by exact_mod_cast hq.trans S.fp
    rw [adjoin_simple_eq_bot_iff.mpr ⟨q,rat⟩,IntermediateField.finrank_bot] at deg
    contradiction
  have ne : S.f 1≠S.f 0 := by
    intro eq
    let K := signedDimensionField sd
    have fm := (spectrum_root_arithmetic S hu 0 false).1
    let s := Algebra.trace ℚ K ⟨(S.f 0:ℂ),fm⟩
    have tr := (S.pair ⟨(S.f 0:ℂ),fm⟩).1
    change (s:ℂ)=(S.f 0:ℂ)+S.τ (S.f 0:ℂ) at tr
    rw [fc,eq] at tr
    apply irr
    refine ⟨s/2,?_⟩
    have a : (s:ℝ)=S.f 0+S.f 0 := by exact_mod_cast tr
    push_cast;linarith only [a]
  have le := ordinary_casimir_root_le sd e hu (z:=(S.f 1:ℂ)) (by
    rw [Polynomial.IsRoot,S.ordinary,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp))
  rw [←S.fp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (S.f_pos 1)] at le
  exact ⟨fc,gc,lt_of_le_of_ne le ne,irr⟩

/-- In the irrational complementary case either choice of the larger
codegree gives the same ordered conjugate pair. -/
theorem signed_complement_orbit (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2) :
    (¬∃ q : ℚ,(q:ℝ)=S.g 2) ∧ S.τ (S.g 2:ℂ)=(S.g 3:ℂ) ∧ S.τ (S.g 3:ℂ)=(S.g 2:ℂ) ∧ S.g 2≠S.g 3 := by
  have irr : ¬∃ q : ℚ,(q:ℝ)=S.g 2 := by
    rintro ⟨q,hq⟩
    obtain ⟨t,_,ht,_⟩ := S.vieta sd e hu ns true
    change (t:ℝ)=S.g 2+S.g 3 at ht
    exact S.rational_complements_excluded sd e hu ns deg ⟨⟨q,hq⟩,⟨t-q,by push_cast;linarith only [ht,hq]⟩⟩
  exact ⟨irr,S.complement_conjugate sd e hu ns true irr⟩

/-- Orthogonality of the positive ordinary row and of the signed dimension
row with their conjugates gives discriminant divisibility for both traces. -/
theorem dimension_trace_divisibility (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    {m : ℕ} (sf : Squarefree m) (large : 1<m) (rm : (Real.sqrt m:ℂ)∈signedDimensionField sd)
    (anti : S.τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    {a A : ℕ} (gtrace : (a:ℝ)=S.g 0+S.g 1) (ftrace : (A:ℝ)=S.f 0+S.f 1) :
    fundamentalDiscriminant m∣a ∧ fundamentalDiscriminant m∣A := by
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  let τ := S.τ
  let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
  let E := signedSquaredDimension sd
  have rank : Fintype.card (SimpleClass C)=4 := by simpa using (Fintype.card_congr e).symm
  obtain ⟨fc,gc,ord,_⟩ := spectrum_conjugates S hu ns deg
  have move : τ D≠D := by
    change S.τ (fusionGlobalFPDim (C:=C) ℂ:ℂ)≠(fusionGlobalFPDim (C:=C) ℂ:ℂ)
    rw [←S.fp,fc];exact_mod_cast ord.ne
  let signed (i : Fin 4) := positiveLiftDimension sd (e i)
  let ordinary (i : Fin 4) : ℂ := fusionFPDim ℂ (e i).rep
  let P := Parameters.read (signedTensor sd e)
  let Q := Parameters.read (ordinaryTensor e)
  have st : P.tensor=signedTensor sd e := read_signedTensor sd e hu
  have ot : Q.tensor=ordinaryTensor e := read_ordinaryTensor sd e hu
  have cs : P.IsCharacter signed := ⟨by simp [signed,hu,positiveLiftDimension_unit],fun i j => by
    rw [st];exact (positiveLiftDimension_mul sd (e i) (e j)).trans (e.sum_comp _).symm⟩
  have cf : Q.IsCharacter ordinary := by
    constructor
    · have eq := fusionObjectClass_iso ℂ (fusionUnitClassRepIso (C:=C) ℂ)
      simp only [ordinary,hu]
      rw [fusionFPDim_eq_basedRing,eq,←fusionFPDim_eq_basedRing,fusionFPDim_unit]
      norm_num
    · intro i j
      rw [ot]
      have h := (fusionFPDim_simple_character (C:=C)).2 (e i) (e j)
      rw [←e.sum_comp] at h
      simp only [ordinary,ordinaryTensor,categoryTable,Int.cast_natCast]
      exact_mod_cast h
  have sm (i) : signed i∈K := subset_adjoin ℚ _ ⟨e i,rfl⟩
  have fm (i) : ordinary i∈K := by
    change (fusionFPDim ℂ (e i).rep:ℂ)∈signedDimensionField sd
    rw [signedDimensionField_eq_perron_of_nonspherical sd rank ns]
    exact fpDim_mem_perronField sd rank ns (e i)
  have den : ∑ i,ordinary i^2=D := by
    have h : fusionGlobalFPDim (C:=C) ℂ=∑ j : SimpleClass C,fusionFPDim ℂ j.rep^2 := by
      unfold fusionGlobalFPDim;congr 1;ext;simp
    simp [ordinary,D,h,←e.sum_comp]
  have en : ∑ i,signed i^2=E := e.sum_comp (fun j => (positiveLiftDimension sd j)^2)
  have ds : signed≠τ ∘ signed := by
    intro fixed
    let L := τ.toRatAlgEquiv.toLinearMap-(LinearMap.id : ℂ →ₗ[ℚ] ℂ)
    have incl : K.toSubalgebra.toSubmodule≤L.ker := by
      rw [signedDimensionField_span,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective i
      exact sub_eq_zero.mpr (congrFun fixed i).symm
    exact move (sub_eq_zero.mp (show τ D-D=0 from incl (perron_mem_signedDimensionField sd)))
  have df : ordinary≠τ ∘ ordinary := by
    intro fixed
    apply move
    rw [←den,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow];exact congrArg (·^2) (congrFun fixed i).symm
  have orth {R : Parameters} {v : Fin 4 → ℂ} (ch : R.IsCharacter v) (ne : v≠τ ∘ v) :
      ∑ i,v i*τ (v i)=0 := by
    have ch' : R.IsCharacter (τ ∘ v) := ⟨by simp [ch.1],fun i j => by simpa using congrArg τ (ch.2 i j)⟩
    exact symmetric_table_characters_orthogonal (fun i j k => (R.tensor i j k:ℂ))
      (fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl) ch.2 ch'.2 ne
  have er : (S.g 0:ℂ)=S.σ E := by
    rw [S.dim];exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (conjugate_signed_dimension_bounds sd S.σ ns).1)
  have em : E∈K := en ▸ K.sum_mem (fun i _ => K.toSubalgebra.pow_mem (sm i) 2)
  have sc := (quadratic_move_trace S.pair ⟨E,em⟩ S.σ).2
  change S.σ E+τ (S.σ E)=_ at sc
  rw [(S.pair ⟨E,em⟩).1] at sc
  constructor
  · apply trace_dvd_of_conjugate_rows S.pair sf large rm anti signed sm cs.integral (orth cs ds)
    simp only [←map_pow,←map_sum,en]
    calc (a:ℂ)=(S.g 0:ℂ)+(S.g 1:ℂ) := by exact_mod_cast gtrace
         _=_ := by rw [←gc,er];exact sc
  · apply trace_dvd_of_conjugate_rows S.pair sf large rm anti ordinary fm cf.integral (orth cf df)
    simp only [←map_pow,←map_sum,den]
    rw [show D=(S.f 0:ℂ) by rw [S.fp],fc]
    exact_mod_cast ftrace

end Papers.Rank4.QuadraticConductor
