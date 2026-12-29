/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticSpectrumCoordinates
public import CatLib.Classification.RankFour.QuadraticFibonacciDimensions
public import CatLib.Classification.RankFour.DualPairSpherical

/-! # The categorical quadratic branch under the conductor estimates of Lemma 3.6

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.QuadraticConductor
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization IntermediateField
open scoped Classical IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {sd : SelfDualSimples C} {e : Fin 4 ≃ SimpleClass C}

/-- The two inequalities (3.9), evaluated on the actual Casimir roots. The
square on the last difference makes the ordering of the last two rows immaterial. -/
structure QuadraticConductorEstimates (S : QuadraticSpectrumData sd e) (c : ℕ) : Prop where
  combined : 2*(1/S.f 1-1/S.f 0)^2+(1/S.g 1-1/S.g 0)^2+(1/S.g 3-1/S.g 2)^2≤4/(c:ℝ)
  signed : (1/S.g 1-1/S.g 0)^2+(1/S.g 3-1/S.g 2)^2≤(c.gcd 4:ℕ)/(c:ℝ)

private theorem pair_sum {c : ℕ} (P : ConjugatePair c) : (P.trace:ℝ)=P.hi+P.lo := by
  unfold ConjugatePair.hi ConjugatePair.lo upperRoot lowerRoot;ring

private theorem coeff_pos {c : ℕ} (P : ConjugatePair c) (ord : P.lo<P.hi) : 0<P.coeff := by
  by_contra! zero
  have z : P.coeff=0 := by omega
  simp [ConjugatePair.hi,ConjugatePair.lo,upperRoot,lowerRoot,z] at ord

/-- From the signed and ordinary conductor estimates on the actual quadratic
spectrum, all arithmetic inputs to §3.4 follow from the category. -/
theorem fibonacci_product_of_quadratic_conductors (hu : e 0=fusionUnitClass ℂ)
    (gap : StrictPerronBounds sd)
    (field : ∀ i : SimpleClass C, (fusionFPDim ℂ i.rep:ℂ)∈signedDimensionField sd)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    (S : QuadraticSpectrumData sd e) {m : ℕ} (sf : Squarefree m) (large : 1<m)
    (radical : (Real.sqrt m:ℂ)∈signedDimensionField sd) (anti : S.τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    (bounds : QuadraticConductorEstimates S (fundamentalDiscriminant m)) :
    S.g 0=5 ∧ fusionGlobalFPDim (C:=C) ℂ=(15+5*Real.sqrt 5)/2 ∧
      Model.fibonacciSquared.Represents C ∧ AdmitsSphericalStructure C := by
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  let c := fundamentalDiscriminant m
  have rank : Fintype.card (SimpleClass C)=4 := by simpa using (Fintype.card_congr e).symm
  obtain ⟨fc,ec,fo,_⟩ := spectrum_conjugates S hu deg
  obtain ⟨irr,gc,back,ne⟩ := signed_complement_orbit S hu gap deg
  obtain ⟨fm,fd⟩ := spectrum_root_arithmetic S hu 0 false
  obtain ⟨em,ed⟩ := spectrum_root_arithmetic S hu 0 true
  obtain ⟨E,eh,el,par⟩ := positive_pair S.pair sf large radical anti em ed.1 ec (S.g_pos 1) S.larger
  obtain ⟨F,fh,fl,_⟩ := positive_pair S.pair sf large radical anti fm fd.1 fc (S.f_pos 1) fo.le
  have Etr := (pair_sum E).trans (congrArg₂ (·+·) eh el)
  have Ftr := (pair_sum F).trans (congrArg₂ (·+·) fh fl)
  obtain ⟨de,df⟩ := dimension_trace_divisibility S hu field deg sf large radical anti Etr Ftr
  have En : (E.norm:ℝ)=S.g 0*S.g 1 := E.product.symm.trans (congrArg₂ (·*·) eh el)
  have Fn : (F.norm:ℝ)=S.f 0*S.f 1 := F.product.symm.trans (congrArg₂ (·*·) fh fl)
  have dnE : E.norm∣E.trace^2 := by
    have tr : (E.trace:ℂ)=(S.g 0:ℂ)+S.τ (S.g 0:ℂ) := by rw [ec];exact_mod_cast Etr
    have nr : (E.norm:ℂ)=(S.g 0:ℂ)*S.τ (S.g 0:ℂ) := by rw [ec];exact_mod_cast En
    exact_mod_cast quadratic_norm_divides_trace_sq S.pair (x:=(S.g 0:ℂ)) em (by exact_mod_cast (S.g_pos 0).ne') ed
      (T:=(E.trace:ℤ)) (L:=(E.norm:ℤ)) (by exact_mod_cast tr) (by exact_mod_cast nr)
  obtain ⟨k,kp,hk,⟨t,ht⟩,_,_,_,order,_⟩ := quadratic_codegree_ratio_of_strict sd gap S.σ K S.τ S.pair
    (perron_mem_signedDimensionField sd) S.signed_mem
  have f1 : S.f 1=(S.τ (fusionGlobalFPDim (C:=C) ℂ:ℂ)).re := by rw [S.fp',S.fp]
  rw [←S.dim,←S.dim',←f1,←S.fp] at hk ht
  rw [←S.dim,←S.fp] at order
  have nprod : (E.norm:ℝ)=(F.norm:ℝ)*k := by rw [En,hk,Fn,mul_comm (k:ℝ)]
  have dfNorm : F.norm∣E.norm := ⟨k,by exact_mod_cast nprod⟩
  have fs := reciprocal_sum_of_real_roots _ (read_ordinaryTensor sd e hu) (ordinaryTensor_associative e)
    S.f S.f_pos S.ordinary
  have gs := reciprocal_sum_of_real_roots _ (read_signedTensor sd e hu) (signedTensor_associative sd e)
    S.g S.g_pos S.signed
  rw [Fin.sum_univ_four] at fs gs
  have upperOrder := S.dim' ▸ S.dim ▸ S.larger
  obtain ⟨l,lp,_,_,_,_,_,_,strict⟩ := quadratic_upper_root_comparison_of_strict sd gap e hu S.σ K S.τ S.pair
    (perron_mem_signedDimensionField sd) S.signed_mem upperOrder
  rw [←S.dim,←S.dim',←f1,←S.fp] at strict
  have ell : (1:ℝ)≤l := by exact_mod_cast lp
  have ge : 1/S.f 0 ≤ 1/S.g 0+1/S.g 1 := by
    have le := one_div_le_one_div_of_le (S.g_pos 0) order.le
    linarith only [le,one_div_pos.mpr (S.g_pos 1)]
  have cmp : 1/S.g 0+1/S.g 1<1/S.f 0+1/S.f 1 := by
    simp only [div_eq_mul_inv,one_mul] at strict ge ⊢
    nlinarith only [strict,mul_nonneg (sub_nonneg.mpr ell) (sub_nonneg.mpr ge)]
  obtain ⟨v,w,vi,wi,vpos,wpos,tr,avg⟩ := S.perron_complement_values sd e hu deg
  have pos {z : ℝ} (all : ∀ g : ℂ ≃ₐ[ℚ] ℂ, ∃ x : ℝ,0<x ∧ g (z:ℂ)=(x:ℂ)) : 0<z := by
    obtain ⟨x,xp,eq⟩ := all (.refl : ℂ ≃ₐ[ℚ] ℂ)
    exact (Complex.ofReal_injective eq) ▸ xp
  have rat : ∃ q : ℚ,(q:ℝ)=v/S.g 2+w/S.g 3 := by
    let d := (S.f 0:ℂ)
    have mem : d⁻¹∈K := K.inv_mem fm
    let a := Algebra.trace ℚ K ⟨d⁻¹,mem⟩
    have tr := (S.pair ⟨d⁻¹,mem⟩).1
    change (a:ℂ)=d⁻¹+S.τ d⁻¹ at tr
    have sr : (a:ℝ)=1/S.f 0+1/S.f 1 := by
      rw [map_inv₀,show S.τ d=(S.f 1:ℂ) from fc] at tr
      simp only [d] at tr
      exact_mod_cast (by simpa [one_div] using tr : (a:ℂ)=1/(S.f 0:ℂ)+1/(S.f 1:ℂ))
    exact ⟨1-a,by push_cast;rw [avg,sr]⟩
  have top : ∃ i j : Fin 4, ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2)) ∧ S.g j<S.g i ∧
       S.τ (S.g i:ℂ)=(S.g j:ℂ) ∧
       ∃ U V : ℕ, (U:ℝ)=S.g i/S.g j+S.g j/S.g i ∧ 3≤U ∧ 0<V ∧ U^2=4+c*V^2 ∧ ShortFunctional c U V := by
    have low : v/S.g 2+w/S.g 3<1/S.g 2+1/S.g 3 := by linarith only [avg,cmp,gs]
    rcases lt_or_gt_of_ne ne with h|h
    · refine ⟨3,2,Or.inr ⟨rfl,rfl⟩,h,back,?_⟩
      obtain ⟨gm,gd⟩ := spectrum_root_arithmetic S hu 3 true
      exact perron_column_unit S.pair sf large radical anti gm gd back (S.g_pos 2) h wi (pos wpos) (pos vpos)
        (tr.imp fun q hq => hq.trans (add_comm ..)) (rat.imp fun q hq => hq.trans (add_comm ..))
        (by linarith only [low])
    · refine ⟨2,3,Or.inl ⟨rfl,rfl⟩,h,gc,?_⟩
      obtain ⟨gm,gd⟩ := spectrum_root_arithmetic S hu 2 true
      exact perron_column_unit S.pair sf large radical anti gm gd gc (S.g_pos 3) h vi (pos vpos) (pos wpos) tr rat low
  obtain ⟨i,j,ij,ord,conj,U,V,ut,u3,vp,pell,short⟩ := top
  obtain ⟨gm,gd⟩ := spectrum_root_arithmetic S hu i true
  obtain ⟨G,gh,gl,_⟩ := positive_pair S.pair sf large radical anti gm gd.1 conj (S.g_pos j) ord.le
  have Gtr : (G.trace:ℝ)=S.g 2+S.g 3 := by
    rw [pair_sum,gh,gl];rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have Gn : (G.norm:ℝ)=S.g 2*S.g 3 := by
    rw [←G.product,gh,gl];rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have dgn := (S.signed_complement_arithmetic_of_spectrum sd e hu irr Gtr Gn).2.2.2.2.2.2 E.norm En
  have Ga : G.mass=1/S.g 2+1/S.g 3 := by
    unfold ConjugatePair.mass;rw [gh,gl];rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have Gg : G.gap^2=(1/S.g 3-1/S.g 2)^2 := by
    unfold ConjugatePair.gap;rw [gh,gl];rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have low : 1<S.g 1 := by
    by_contra! h
    have lt := one_le_one_div (S.g_pos 1) h
    linarith only [gs,lt,one_div_pos.mpr (S.g_pos 0),one_div_pos.mpr (S.g_pos 2),one_div_pos.mpr (S.g_pos 3)]
  have profile : c=5 ∧ E.hi=5 ∧ F.hi=(15+5*Real.sqrt 5)/2 := by
    refine profile_of_conductor_estimates (fundamentalDiscriminant_range large sf) E F G
      ?_ ?_ ?_ ?_ par de df dnE dgn dfNorm ?_ ?_ ?_ ?_ u3 vp pell short ?_ ?_
    · rw [Ga];unfold ConjugatePair.mass;rw [el,eh];linarith only [gs]
    · unfold ConjugatePair.mass;rw [fh,fl];linarith only [fs,one_div_pos.mpr (S.f_pos 2),one_div_pos.mpr (S.f_pos 3)]
    · rwa [eh,fh]
    · rwa [el]
    · apply coeff_pos; rwa [gh,gl]
    · apply coeff_pos; rwa [fh,fl]
    · exact ⟨t,by rwa [eh,el,fh,fl]⟩
    · rwa [gh,gl]
    · rw [Gg];simpa only [ConjugatePair.gap,el,eh,fl,fh] using bounds.combined
    · rw [Gg];simpa only [ConjugatePair.gap,el,eh] using bounds.signed
  obtain ⟨disc,dim,perron⟩ := profile
  have five : m=5 := by
    unfold c fundamentalDiscriminant at disc
    split at disc <;> omega
  have big : fusionGlobalFPDim (C:=C) ℂ=(15+5*Real.sqrt 5)/2 := S.fp.symm.trans (fh.symm.trans perron)
  obtain ⟨oi,unit,mass,orth⟩ := perron_row_data S hu deg
  let d (i : Fin 4) := fusionFPDim ℂ (e i).rep
  have smallUnit : d 0=1 := by change (d 0:ℂ)=1 at unit;exact_mod_cast unit
  have mass' : ∑ i,d i^2=(15+5*Real.sqrt 5)/2 := by
    change ∑ i,(d i:ℂ)^2=(fusionGlobalFPDim (C:=C) ℂ:ℂ) at mass
    rw [←big];exact_mod_cast mass
  have rm : (Real.sqrt 5:ℂ)∈K := by simpa only [five,Nat.cast_ofNat] using radical
  have am : S.τ (Real.sqrt 5:ℂ)= -(Real.sqrt 5:ℂ) := by simpa only [five,Nat.cast_ofNat] using anti
  obtain ⟨p,un,dims⟩ := fibonacci_dimensions_of_orthogonality S.pair rm am d
    (fun i => fusionFPDim_simple_character.1 (e i)) smallUnit oi (fun i => field (e i)) orth mass'
  exact ⟨eh.symm.trans dim,big,fibonacci_product_of_simple_dimensions sd (p.trans e)
    (by change e (p 0)=_;rw [un,hu]) dims⟩

/-- The quadratic strict branch of Theorem 3.1. The conductor bounds force
the original global dimension to be five and identify the based ring. -/
theorem exceptional_of_quadratic_conductors (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (gap : StrictPerronBounds sd)
    (common : signedDimensionField sd=ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯)
    (field : ∀ i : SimpleClass C, (fusionFPDim ℂ i.rep:ℂ)∈signedDimensionField sd)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    (conductor : ∀ (e : Fin 4 ≃ SimpleClass C) (_ : e 0=fusionUnitClass ℂ) (S : QuadraticSpectrumData sd e) (m : ℕ),
      1<m → Squarefree m → (Real.sqrt m:ℂ)∈signedDimensionField sd →
      S.τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ) → QuadraticConductorEstimates S (fundamentalDiscriminant m)) :
    signedSquaredDimension sd=5 ∧ fusionGlobalFPDim (C:=C) ℂ=(15+5*Real.sqrt 5)/2 ∧
      Model.fibonacciSquared.Represents C ∧ AdmitsSphericalStructure C := by
  obtain ⟨e,hu,_⟩ := category_number_duality ℂ rank
  obtain ⟨S⟩ := exists_quadratic_spectrum_of_common_field sd e hu common deg
  let : FiniteDimensional ℚ (signedDimensionField sd) := (signedDimensionField_finite sd).1
  obtain ⟨fc,_,fo,irr⟩ := spectrum_conjugates S hu deg
  obtain ⟨fm,fd⟩ := spectrum_root_arithmetic S hu 0 false
  obtain ⟨m,large,sf,rm,anti⟩ := exists_squarefree_radical S.pair fo fm fd.1 fc irr
  obtain ⟨h,rest⟩ := fibonacci_product_of_quadratic_conductors hu gap field deg S sf large rm anti
    (conductor e hu S m large sf rm anti)
  refine ⟨S.σ.injective ?_,rest⟩
  rw [map_ofNat]
  apply Complex.ext
  · simpa only [Complex.re_ofNat,←S.dim] using h
  · simpa only [Complex.im_ofNat] using (signed_dimension_perron_bound sd S.σ).1

/-- The quadratic branch of rank-four sphericality follows directly from
(3.9) for the field of the actual character values. -/
theorem spherical_of_quadratic_conductors (rank : Fintype.card (SimpleClass C)=4)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    (conductor : ∀ (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (_ : e 0=fusionUnitClass ℂ)
      (S : QuadraticSpectrumData sd e) (m : ℕ), 1<m → Squarefree m →
      (Real.sqrt m:ℂ)∈signedDimensionField sd → S.τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ) →
      QuadraticConductorEstimates S (fundamentalDiscriminant m)) :
    AdmitsSphericalStructure C := by
  by_contra ns
  have sd : SelfDualSimples C := by
    by_contra no
    exact ns (spherical_of_not_selfDualSimples rank no)
  have common := signedDimensionField_eq_perron_of_nonspherical sd rank ns
  have field (i : SimpleClass C) : (fusionFPDim ℂ i.rep:ℂ)∈signedDimensionField sd := by
    rw [common];exact fpDim_mem_perronField sd rank ns i
  exact ns (exceptional_of_quadratic_conductors sd rank (strictPerronBounds_of_nonspherical sd ns)
    common field deg (conductor sd)).2.2.2

end CatLib.RankFour.QuadraticConductor
