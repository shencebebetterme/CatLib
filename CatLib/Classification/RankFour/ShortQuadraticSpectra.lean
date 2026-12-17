/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:47:27 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuadraticCharacterCoordinates
public import CatLib.Classification.RankFour.QuadraticOrbitArithmetic

/-! # The two signed quadratic character orbits

The real numerical inputs are the eigenvalues of the two actual Casimir
operators. The trace and norm of their selected conjugate pairs determine
the common quadratic field.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization FusionCenter IntermediateField Polynomial
open scoped Classical Polynomial
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem QuadraticSpectrumData.upper_quotient (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C) (S : QuadraticSpectrumData sd e) :
    let u := S.g 1/S.f 1
    ∃ (k z : ℕ), 0<k ∧ k+2≤z ∧ S.g 0*S.g 1=k*(S.f 0*S.f 1) ∧
      (k:ℝ)<u ∧ u<S.g 1 ∧ u*S.g 0=k*S.f 0 ∧ u+k/u=z ∧
      (u:ℂ)∈signedDimensionField sd ∧ IsIntegral ℤ (u:ℂ) ∧ S.τ (u:ℂ)=(k:ℂ)/(u:ℂ) := by
  intro u
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  let D := fusionGlobalFPDim (C:=C) ℂ
  let D' := (S.τ (D:ℂ)).re
  let E := (S.σ (signedSquaredDimension sd)).re
  let e' := (S.τ (S.σ (signedSquaredDimension sd))).re
  have f1 : S.f 1=D' := S.fp'.trans (by rw [S.fp])
  have U : u=e'/D' := by change S.g 1/S.f 1=_;rw [S.dim',f1]
  have ep := (conjugate_signed_dimension_bounds sd S.σ ns).2.1
  have real {x : ℂ} (h : x.im=0) : (x.re:ℂ)=x := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)
  have er : (E:ℂ)=S.σ (signedSquaredDimension sd) := real (conjugate_signed_dimension_bounds sd S.σ ns).1
  have er' : (e':ℂ)=S.τ (S.σ (signedSquaredDimension sd)) :=
    real (conjugate_signed_dimension_bounds sd (S.σ.trans S.τ.toRatAlgEquiv) ns).1
  have dr : (D':ℂ)=S.τ (D:ℂ) := real (globalFPDim_conjugate_positive sd S.τ).2
  have order : e'≤E := by simpa only [S.dim,S.dim'] using S.larger
  obtain ⟨k,kp,norm,low,hi,upper,ui,⟨z,tr⟩,_⟩ := quadratic_upper_root_comparison sd ns e hu S.σ K S.τ S.pair
    (perron_mem_signedDimensionField sd) S.signed_mem order
  have zi := quadratic_quotient_trace_lower kp low tr
  have zz : (z.toNat:ℤ)=z := Int.toNat_of_nonneg (by omega)
  have uc : (u:ℂ)=S.τ ((E:ℂ)/(D:ℂ)) := by rw [U,map_div₀,er,←dr,←er'];exact Complex.ofReal_div ..
  have base := K.div_mem (er ▸ S.signed_mem) (perron_mem_signedDimensionField sd)
  have eq : (k:ℝ)/u=E/D := by rw [U,upper];field_simp;rfl
  refine ⟨k,z.toNat,kp,by omega,?_,U ▸ low,?_,?_,?_,uc ▸ (trace_conjugate S.pair base).1,U ▸ ui,?_⟩
  · simpa only [S.dim,S.dim',S.fp,f1] using norm
  · rw [U,S.dim'];exact hi
  · rw [U,S.dim,S.fp];exact (eq_div_iff ep.ne').mp upper
  · rw [U];exact tr.trans (by exact_mod_cast zz.symm)
  · rw [uc,(trace_conjugate S.pair base).2,←uc];exact_mod_cast eq.symm

/-- Cauchy's inequality for the two ordinary complementary reciprocals,
and the signed inverse-square sum for an arbitrary complementary pair. -/
theorem QuadraticSpectrumData.moment_bounds (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (S : QuadraticSpectrumData sd e) {T L : ℕ}
    (sum : (T:ℝ)=S.g 2+S.g 3) (prod : (L:ℝ)=S.g 2*S.g 3) :
    let u := S.g 1/S.f 1
    ∃ U V : ℝ, (u/S.g 1)^2+(1-(1/S.f 0+u/S.g 1))^2/2≤U ∧
      (1/S.g 1)^2+((T:ℝ)/L)^2-2/L≤V ∧
      S.g 0*(U+V-1)≤1+Real.sqrt (3*(S.g 0-1)) := by
  intro u
  let U := (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
  let V := (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re
  have mass := reciprocal_sum_of_real_roots _ (read_ordinaryTensor sd e hu)
    (ordinaryTensor_associative e) S.f S.f_pos S.ordinary
  rw [Fin.sum_univ_four] at mass
  have ratio : u/S.g 1=1/S.f 1 := by change (S.g 1/S.f 1)/S.g 1=_;field_simp [(S.g_pos 1).ne']
  have moment (t : SignedTensor) (f : Fin 4 → ℝ) (p : ∀ i,0<f i)
      (poly : tensorCasimirPolynomial t=∏ i,(X-Polynomial.C (f i:ℂ))) :
      (reciprocalSquareMoment (tensorCasimirPolynomial t)).re=∑ i,(1/f i)^2 := by
    rw [poly,reciprocalSquareMoment_roots _ (fun i => by exact_mod_cast (p i).ne')]
    rw [←Complex.ofReal_re (∑ i,(1/f i)^2)];simp [one_div]
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (CategoryTheory.Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center (Cover sd)))
  refine ⟨U,V,?_,?_,by rw [S.dim];exact casimir_second_moment sd e hu S.σ⟩
  · rw [ratio,show U=_ from moment _ _ S.f_pos S.ordinary,Fin.sum_univ_four,
      show 1-(1/S.f 0+1/S.f 1)=1/S.f 2+1/S.f 3 by linarith only [mass]]
    nlinarith only [sq_nonneg (1/S.f 0),sq_nonneg (1/S.f 2-1/S.f 3)]
  · have xy : ((T:ℝ)/L)^2-2/L=(1/S.g 2)^2+(1/S.g 3)^2 := by
      rw [sum,prod];field_simp [(S.g_pos 2).ne',(S.g_pos 3).ne'];ring
    rw [show V=_ from moment _ _ S.g_pos S.signed,Fin.sum_univ_four]
    linarith only [xy,sq_nonneg (1/S.g 0)]

/-- The trace and norm of the complementary signed pair and the main
signed pair satisfy both d-number and central-induction divisibilities. -/
theorem QuadraticSpectrumData.signed_complement_arithmetic_of_spectrum (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (S : QuadraticSpectrumData sd e) (irr : ¬∃ q : ℚ,(q:ℝ)=S.g 2) {T L : ℕ}
    (sum : (T:ℝ)=S.g 2+S.g 3) (prod : (L:ℝ)=S.g 2*S.g 3) :
    let G := (S.g 2:ℂ)
    G∈signedDimensionField sd ∧ IsIntegral ℤ G ∧ S.τ G=(S.g 3:ℂ) ∧
      ((T:ℕ):ℂ)=G+S.τ G ∧ ((L:ℕ):ℂ)=G*S.τ G ∧ L∣T^2 ∧
      (∀ H : ℕ,(H:ℝ)=S.g 0*S.g 1 → L∣H) := by
  intro G
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  have nz : G≠0 := by dsimp only [G];exact_mod_cast (S.g_pos 2).ne'
  have full (j) : (tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e)).eval (S.g j:ℂ)=0 := by
    rw [eval_mul,S.signed,eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
  have gm := casimir_root_mem_signed_field sd e nz (full 2)
  have dn := casimir_root_isDNumber sd e hu (full 2)
  have gc : S.τ G=(S.g 3:ℂ) := (S.complement_conjugate_of_spectrum sd e hu true irr).1
  have st : (T:ℂ)=G+S.τ G := by rw [gc];dsimp only [G];exact_mod_cast sum
  have pn : (L:ℂ)=G*S.τ G := by rw [gc];dsimp only [G];exact_mod_cast prod
  have dv := quadratic_norm_divides_trace_sq S.pair gm nz dn (T:=(T:ℤ)) (L:=(L:ℤ))
    (by exact_mod_cast st) (by exact_mod_cast pn)
  refine ⟨gm,dn.1,gc,st,pn,by exact_mod_cast dv,?_⟩
  intro H hH
  let E := S.σ (signedSquaredDimension sd)
  have real {x : ℂ} (h : x.im=0) : (x.re:ℂ)=x := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)
  have er : (S.g 0:ℂ)=E := by rw [S.dim];exact real (signed_dimension_perron_bound sd S.σ).1
  have er' : (S.g 1:ℂ)=S.τ E := by rw [S.dim'];exact real (signed_dimension_perron_bound sd (S.σ.trans S.τ.toRatAlgEquiv)).1
  have hH' : (H:ℂ)=E*S.τ E := by rw [←er',←er];exact_mod_cast hH
  have pre : (tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e)).eval (S.σ.symm G)=0 := by
    have p (R : Parameters) : S.σ.toRingHom (R.casimir.charpoly.eval₂ (Int.castRingHom ℂ) (S.σ.symm G))=
        R.casimir.charpoly.eval₂ (Int.castRingHom ℂ) G := by
      rw [Polynomial.hom_eval₂]
      congr 1
      · exact Subsingleton.elim _ _
      · exact S.σ.apply_symm_apply G
    have transfer (A : SignedTensor) (read : (Parameters.read A).tensor=A) :
        S.σ ((tensorCasimirPolynomial A).eval (S.σ.symm G))=(tensorCasimirPolynomial A).eval G := by
      rw [←read,tensorCasimirPolynomial_parameters,eval_map,eval_map]
      exact p _
    apply S.σ.injective
    rw [eval_mul,map_mul,transfer _ (read_ordinaryTensor sd e hu),transfer _ (read_signedTensor sd e hu),map_zero,←eval_mul]
    exact full 2
  have vi := casimir_root_quotient_integral sd e ((_root_.map_ne_zero S.σ.symm).mpr nz) pre
  have qr : IsIntegral ℤ (E/G) := by simpa [E] using vi.map (S.σ.toAlgHom.restrictScalars ℤ)
  obtain ⟨_,n,_,nr⟩ := RankThree.quadratic_trace_norm_integers K S.pair (K.div_mem S.signed_mem gm) qr
  have gn : S.τ G≠0 := (_root_.map_ne_zero S.τ).mpr nz
  rw [map_div₀] at nr
  field_simp [nz,gn] at nr
  have div : (L:ℤ)∣(H:ℤ) := ⟨n,by exact_mod_cast (show (H:ℂ)=L*(n:ℂ) by rw [hH',pn];linear_combination -nr)⟩
  exact_mod_cast div

/-- Divisibilities for a nonspherical category. -/
theorem QuadraticSpectrumData.signed_complement_arithmetic (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) (_ns : ¬AdmitsSphericalStructure C)
    (S : QuadraticSpectrumData sd e) (irr : ¬∃ q : ℚ,(q:ℝ)=S.g 2) {T L : ℕ}
    (sum : (T:ℝ)=S.g 2+S.g 3) (prod : (L:ℝ)=S.g 2*S.g 3) :
    let G := (S.g 2:ℂ)
    G∈signedDimensionField sd ∧ IsIntegral ℤ G ∧ S.τ G=(S.g 3:ℂ) ∧
      ((T:ℕ):ℂ)=G+S.τ G ∧ ((L:ℕ):ℂ)=G*S.τ G ∧ L∣T^2 ∧
      (∀ H : ℕ,(H:ℝ)=S.g 0*S.g 1 → L∣H) :=
  S.signed_complement_arithmetic_of_spectrum sd e hu irr sum prod

/-- The two nonsquare discriminants have the same quadratic square class. -/
theorem QuadraticSpectrumData.signed_discriminant_square (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (S : QuadraticSpectrumData sd e) (irr : ¬∃ q : ℚ,(q:ℝ)=S.g 2) {T L k z : ℕ}
    (sum : (T:ℝ)=S.g 2+S.g 3) (prod : (L:ℝ)=S.g 2*S.g 3) {u : ℝ}
    (um : (u:ℂ)∈signedDimensionField sd) (ui : IsIntegral ℤ (u:ℂ))
    (uc : S.τ (u:ℂ)=(k:ℂ)/(u:ℂ)) (up : 0<u) (trace : u+(k:ℝ)/u=z) :
    IsSquare ((T^2-4*L)*(z^2-4*k)) := by
  let : FiniteDimensional ℚ (signedDimensionField sd) := (signedDimensionField_finite sd).1
  obtain ⟨gm,gi,_,st,pn,_,_⟩ := S.signed_complement_arithmetic sd e hu ns irr sum prod
  have ut : (z:ℂ)=(u:ℂ)+S.τ (u:ℂ) := by rw [uc];exact_mod_cast trace.symm
  have un : (k:ℂ)=(u:ℂ)*S.τ (u:ℂ) := by rw [uc];field_simp [show (u:ℂ)≠0 by exact_mod_cast up.ne']
  obtain ⟨b,hb⟩ := quadratic_discriminant_product S.pair gm um gi ui (T:=(T:ℤ)) (L:=(L:ℤ)) (z:=(z:ℤ)) (k:=(k:ℤ))
    (by exact_mod_cast st) (by exact_mod_cast pn) (by exact_mod_cast ut) (by exact_mod_cast un)
  have disc := quadratic_pair_discriminant sum prod (S.complement_conjugate sd e hu ns true irr).2.2 irr
  have dt : 4*k≤z^2 := by
    have nu : u*((k:ℝ)/u)=k := by field_simp [up.ne']
    have d : (4:ℝ)*k≤(z:ℝ)^2 := by rw [←trace];nlinarith only [sq_nonneg (u-(k:ℝ)/u),nu]
    exact_mod_cast d
  apply Int.isSquare_natCast_iff.mp
  exact ⟨b,by push_cast [Nat.cast_sub disc.1.le,Nat.cast_sub dt];simpa [sq] using hb.symm⟩

/-- Orthogonality forces the complementary trace to be divisible by five
whenever the large quotient has norm one and trace three. -/
theorem QuadraticSpectrumData.five_dvd_short_signed_trace (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (S : QuadraticSpectrumData sd e) (irr : ¬∃ q : ℚ,(q:ℝ)=S.g 2)
    (large : 1000≤S.f 0) (short : S.g 2*S.g 3<100) {T L : ℕ}
    (sum : (T:ℝ)=S.g 2+S.g 3) (prod : (L:ℝ)=S.g 2*S.g 3) {u : ℝ}
    (um : (u:ℂ)∈signedDimensionField sd) (ui : IsIntegral ℤ (u:ℂ))
    (uc : S.τ (u:ℂ)=1/(u:ℂ)) (up : 0<u) (ut : u+1/u=3) : 5∣T := by
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  let P := Parameters.read (signedTensor sd e)
  have read : P.tensor=signedTensor sd e := read_signedTensor sd e hu
  have factor : tensorCasimirPolynomial P.tensor=∏ j,(X-Polynomial.C (S.g j:ℂ)) := by rw [read,S.signed]
  have G (i) : (tensorCasimirPolynomial P.tensor).eval (S.g i:ℂ)=0 := by
    rw [factor,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨a,ha,ma⟩ := P.exists_character_of_casimir_root (read ▸ signedTensor_associative sd e) _ (G 2)
  obtain ⟨gm,_,gc,_,_,_,_⟩ := S.signed_complement_arithmetic sd e hu ns irr sum prod
  obtain ⟨_,back,diff⟩ := S.complement_conjugate sd e hu ns true irr
  have main : 1000<S.g 0*S.g 1 := by
    obtain ⟨k,_,kp,_,norm,_⟩ := S.upper_quotient sd e hu ns
    have fp : 1<S.f 1 := by rw [S.fp',S.fp];exact globalFPDim_conjugate_gt_one sd e hu S.τ
    have k1 : (1:ℝ)≤k := by exact_mod_cast kp
    nlinarith only [large,mul_pos (S.f_pos 0) (sub_pos.mpr fp),norm,
      mul_nonneg (sub_nonneg.mpr k1) (mul_pos (S.f_pos 0) (S.f_pos 1)).le]
  have real {x : ℂ} (im : x.im=0) : (x.re:ℂ)=x := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr im)
  have er : (S.g 0:ℂ)=S.σ (signedSquaredDimension sd) := by rw [S.dim];exact real (conjugate_signed_dimension_bounds sd S.σ ns).1
  have er' : (S.g 1:ℂ)=S.τ (S.σ (signedSquaredDimension sd)) := by rw [S.dim'];exact real (conjugate_signed_dimension_bounds sd (S.σ.trans S.τ.toRatAlgEquiv) ns).1
  have c0 : S.τ (S.g 0:ℂ)=(S.g 1:ℂ) := by rw [er,er']
  have c1 : S.τ (S.g 1:ℂ)=(S.g 0:ℂ) := by rw [er,er',(trace_conjugate S.pair S.signed_mem).2]
  have sep (i : Fin 4) (same : S.g i=S.g 2) : i=2 := by
    fin_cases i
    · change S.g 0=S.g 2 at same
      have eq := congrArg (fun r : ℝ => S.τ (r:ℂ)) same
      rw [c0,gc] at eq
      rw [same,Complex.ofReal_injective eq] at main
      linarith
    · change S.g 1=S.g 2 at same
      have eq := congrArg (fun r : ℝ => S.τ (r:ℂ)) same
      rw [c1,gc] at eq
      rw [same,Complex.ofReal_injective eq,mul_comm] at main
      linarith
    · rfl
    · exact (diff same.symm).elim
  have simple := Parameters.simple_of_unique_label S.g factor sep
  have fixed := ha.mem_field_of_simple_codegree K gm ma simple
  let b := S.τ ∘ a
  have hb : P.IsCharacter b := ⟨by simp [b,ha.1],fun i j => by simpa [b] using congrArg S.τ (ha.2 i j)⟩
  have mb : ∑ j,b j^2=(S.g 3:ℂ) := by simpa [b,map_sum,map_pow,gc] using congrArg S.τ ma
  have moved : a≠b := by
    intro same
    rw [←same,ma] at mb
    exact diff (Complex.ofReal_injective mb)
  have orth := symmetric_table_characters_orthogonal (fun i j k => (P.tensor i j k:ℂ))
    (fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl) ha.2 hb.2 moved
  let r := 2*(u:ℂ)-3
  have tr : (u:ℂ)+1/(u:ℂ)=3 := by exact_mod_cast ut
  have rs : r^2=5 := by
    field_simp [show (u:ℂ)≠0 by exact_mod_cast up.ne'] at tr
    dsimp [r];linear_combination 4*tr
  have anti : S.τ r= -r := by dsimp [r];rw [map_sub,map_mul,map_ofNat,map_ofNat,uc];linear_combination 2*tr
  have dv := five_dvd_conjugate_character_trace S.pair a fixed ha.integral orth
    (K.sub_mem (K.mul_mem (K.natCast_mem 2) um) (K.natCast_mem 3))
    (((isIntegral_natCast (R:=ℤ) (B:=ℂ) 2).mul ui).sub (isIntegral_natCast 3)) rs anti
    (T:=(T:ℤ)) (by change ((T:ℤ):ℂ)=(∑ j,a j^2)+(∑ j,b j^2);rw [ma,mb];exact_mod_cast sum)
  exact_mod_cast dv

end CatLib.RankFour
