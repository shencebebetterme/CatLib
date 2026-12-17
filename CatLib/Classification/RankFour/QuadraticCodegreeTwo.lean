/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:02:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CentralDimensionField
public import CatLib.Classification.RankFour.CodegreeTwo
public import CatLib.Classification.RankFour.QuadraticThreeCutoff
public import CatLib.Classification.RankFour.CasimirRootMoments

/-! # The small complementary codegrees in the signed quadratic case

The chosen signed table comes from the sphericalization of the original
category. A Casimir root equal to two fixes its integral quotient table.
Quadratic conjugation and central induction then bound its other rational row.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] FusionCenter.centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Under the quadratic hypothesis, a signed Casimir root two in a
putative nonspherical category leaves one of the integral codegrees
3 and 6 in a fixed-quotient presentation of its signed table. The latter
case has global Frobenius–Perron dimension strictly below 234. -/
private theorem signed_casimir_two_analysis (sd : SelfDualSimples C) (l : Fin 4 ≃ SimpleClass C)
    (lu : l 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ (signedDimensionField sd)=2)
    (root : (tensorCasimirPolynomial (signedTensor sd l)).eval 2=0) :
    fusionGlobalFPDim (C:=C) ℂ<1000 ∧
    ∃ (e : Fin 4 ≃ SimpleClass C) (s : ℤ) (Q : FixedQuotient) (r t : ℤ) (σ τ : ℂ ≃+* ℂ),
      e 0=fusionUnitClass ℂ ∧ (s=1 ∨ s= -1) ∧ signedTensor sd e=Q.tensor s ∧
      Q.Character (r:ℂ) (t:ℂ) ∧ (2+r^2+t^2=3 ∨ (2+r^2+t^2=6 ∧ fusionGlobalFPDim (C:=C) ℂ<234)) ∧
      (τ (σ (signedSquaredDimension sd))).re ≤ (σ (signedSquaredDimension sd)).re ∧
      1/(σ (signedSquaredDimension sd)).re+1/(τ (σ (signedSquaredDimension sd))).re=1/2-1/((2+r^2+t^2:ℤ):ℝ) := by
  let K := signedDimensionField sd
  let D := fusionGlobalFPDim (C:=C) ℂ
  let E₀ := signedSquaredDimension sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  have Dmem : (D:ℂ)∈K := perron_mem_signedDimensionField sd
  have rank : Fintype.card (SimpleClass C)=4 := by simpa using (Fintype.card_congr l).symm
  have irr : ¬∃ q : ℚ,(q:ℂ)=(D:ℂ) := by
    rintro ⟨q,cast⟩
    have small : ℚ⟮(D:ℂ)⟯≤⊥ := adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr ⟨q,cast⟩)
    rw [signedDimensionField_eq_perron_of_nonspherical sd rank ns,le_antisymm small bot_le,
      IntermediateField.finrank_bot] at degree
    contradiction
  obtain ⟨τ,move,pair⟩ := RankThree.quadratic_embedding_pair K degree Dmem irr
  obtain ⟨e,s,Q,hu,sg,tab⟩ := fixed_table_of_casimir_two sd l lu true root
  change signedTensor sd e=Q.tensor s at tab
  let a i := positiveLiftDimension sd (e i)
  have au : a 0=1 := by simp [a,hu,positiveLiftDimension_unit]
  have mult (i j) : a i*a j=∑ k,(Q.tensor s i j k:ℂ)*a k := by
    rw [←tab];exact (positiveLiftDimension_mul sd (e i) (e j)).trans (e.sum_comp _).symm
  have a2 : a 2≠0 := by
    rw [show a 2=((dimensionCharacters sd).signed (e 2):ℂ) from ((dimensionCharacters sd).signed_eq _).symm]
    exact_mod_cast (dimensionCharacters sd).signed_ne_zero (e 2)
  have gen : a 1=(s:ℂ) := by
    apply mul_right_cancel₀ a2
    simpa [FixedQuotient.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] using mult 1 2
  have signed := Q.character_of_tensor sg au gen mult
  have sm : 2+a 2^2+a 3^2=E₀ := by
    change _=∑ i,(positiveLiftDimension sd i)^2
    rw [←e.sum_comp]
    change _=∑ i,a i^2
    rw [Fin.sum_univ_four,au,gen]
    rcases sg with h|h <;> rw [h] <;> norm_num
  have amem (i) : a i∈K := subset_adjoin ℚ _ ⟨e i,rfl⟩
  have Emem : E₀∈K := sm ▸ K.add_mem (K.add_mem (K.natCast_mem 2) (K.pow_mem (amem 2) 2)) (K.pow_mem (amem 3) 2)
  have moved : a 2≠τ (a 2) ∨ a 3≠τ (a 3) := by
    by_contra! eq
    let F := τ.toRatAlgEquiv.toLinearMap - (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
    have incl : K.toSubalgebra.toSubmodule ≤ F.ker := by
      rw [signedDimensionField_span,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective i
      change τ (a i)-a i=0
      apply sub_eq_zero.mpr
      fin_cases i
      · change τ (a 0)=a 0;rw [au,map_one]
      · change τ (a 1)=a 1;rw [gen,map_intCast]
      · exact eq.1.symm
      · exact eq.2.symm
    exact move (sub_eq_zero.mp (show τ (D:ℂ)-(D:ℂ)=0 from incl Dmem))
  obtain ⟨σ,choice,order⟩ : ∃ σ : ℂ ≃+* ℂ, (σ=RingEquiv.refl ℂ ∨ σ=τ) ∧ (τ (σ E₀)).re≤(σ E₀).re := by
    by_cases le : (τ E₀).re≤E₀.re
    · exact ⟨RingEquiv.refl ℂ,Or.inl rfl,le⟩
    · exact ⟨τ,Or.inr rfl,by rw [(trace_conjugate pair Emem).2];exact le_of_not_ge le⟩
  have smem {z : ℂ} (h : z∈K) : σ z∈K := by
    rcases choice with rfl|rfl
    exacts [h,(trace_conjugate pair h).1]
  let E := (σ E₀).re
  let E' := (τ (σ E₀)).re
  have actual {z : ℂ} (h : z.im=0) : (z.re:ℂ)=z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)
  have Er : (E:ℂ)=σ E₀ := actual (conjugate_signed_dimension_bounds sd σ.toRatAlgEquiv ns).1
  have E'r : (E':ℂ)=τ (σ E₀) := actual (conjugate_signed_dimension_bounds sd (σ.trans τ).toRatAlgEquiv ns).1
  let row : FixedQuadraticRow Q K τ E E' := {
    x := σ (a 2), y := σ (a 3), character := signed.map σ
    x_mem := smem (amem 2), y_mem := smem (amem 3)
    moved := by
      rcases choice with h|h
      · rw [h];exact moved
      · rw [h];exact moved.imp τ.injective.ne τ.injective.ne
    mass := by rw [Er,←sm];simp [map_ofNat]
    conjugate := by rw [E'r,←sm];simp [map_ofNat] }
  obtain ⟨k,kp,_,below,above,upper,ui,⟨z,tr⟩,_⟩ := quadratic_upper_root_comparison sd ns e hu
    σ.toRatAlgEquiv K τ pair Dmem (smem Emem) order
  let u := E'/(τ (D:ℂ)).re
  have dr : ((τ (D:ℂ)).re:ℂ)=τ (D:ℂ) := actual (globalFPDim_conjugate_positive sd τ).2
  have value : (u:ℂ)=τ (σ E₀ / (D:ℂ)) := by rw [map_div₀,←dr,←E'r];exact Complex.ofReal_div ..
  have lowerMem := K.div_mem (smem Emem) Dmem
  have um : (u:ℂ)∈K := value ▸ (trace_conjugate pair lowerMem).1
  have uc : τ (u:ℂ)=(k:ℂ)/(u:ℂ) := by
    have eq : (k:ℝ)/u=E/D := by
      change u=(k:ℝ)*D/E at upper
      rw [upper];field_simp
    rw [value,(trace_conjugate pair lowerMem).2,←value,←Er]
    exact_mod_cast eq.symm
  obtain ⟨r,t,χ,h,recip⟩ := row.short_complement pair
    (conjugate_signed_dimension_bounds sd (σ.trans τ).toRatAlgEquiv ns).2.1 order kp below above tr um ui uc upper (fun r t hc => by
      rw [Er]
      have div := fixed_rational_codegree_quotient sd e hu true sg tab hc
      simpa [map_ofNat,E₀] using div.map (σ.toRatAlgEquiv.toAlgHom.restrictScalars ℤ))
  refine ⟨?_,e,s,Q,r,t,σ,τ,hu,sg,tab,χ,h,order,recip⟩
  rcases h with three|six
  · have rt := signed_fixed_two_root sd e hu sg tab
    have rh := signed_fixed_character_root sd e hu sg tab χ
    rw [three,Int.cast_ofNat] at rh
    have div2 : IsIntegral ℤ (E₀/2) := casimir_root_quotient_integral sd e (by norm_num) (by rw [Polynomial.eval_mul,rt,mul_zero])
    have div3 : IsIntegral ℤ (E₀/3) := casimir_root_quotient_integral sd e (by norm_num) (by rw [Polynomial.eval_mul,rh,mul_zero])
    let O := Parameters.read (ordinaryTensor e)
    let S := Parameters.read (signedTensor sd e)
    let D' := (τ (D:ℂ)).re
    have dp : 0<D' := (globalFPDim_conjugate_positive sd τ).1
    have ep : 0<E' := (conjugate_signed_dimension_bounds sd (σ.trans τ).toRatAlgEquiv ns).2.1
    have oe : O.tensor=ordinaryTensor e := read_ordinaryTensor sd e hu
    have se : S.tensor=signedTensor sd e := read_signedTensor sd e hu
    have om := O.root_sq_le_moment (by rw [oe];exact ordinaryTensor_associative e)
      (z:=D') (by rw [oe,dr];exact ordinary_conjugate_casimir_root sd e hu τ)
    have smom := S.two_roots_sq_le_moment (by rw [se];exact signedTensor_associative sd e)
      (z:=2) (w:=3) (by norm_num) (by rw [se];exact_mod_cast rt) (by rw [se];exact_mod_cast rh)
    rw [oe] at om
    rw [se] at smom
    let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
    let := fusionCategory_center ℂ (Cover sd)
    let : Finite (SimpleClass (CategoryTheory.Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
    let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center (Cover sd)))
    apply row.three_cutoff pair χ three _ _ um ui uc tr ep order kp below above upper _ _ smom
      (casimir_second_moment sd e hu σ.toRatAlgEquiv)
    · rw [Er];simpa [map_ofNat] using div2.map (σ.toRatAlgEquiv.toAlgHom.restrictScalars ℤ)
    · rw [Er];simpa [map_ofNat] using div3.map (σ.toRatAlgEquiv.toAlgHom.restrictScalars ℤ)
    · rw [three] at recip;exact recip.trans (by norm_num)
    · have eq : u/E'=1/D' := by change (E'/D')/E'=1/D';field_simp
      rwa [eq]
  · exact six.2.trans (by norm_num)

/-- Under the quadratic hypothesis, a signed Casimir root two in a
putative nonspherical category leaves one of the integral codegrees
3 and 6 in a fixed-quotient presentation of its signed table. The latter
case has global Frobenius–Perron dimension strictly below 234. -/
theorem signed_casimir_two_short_complement (sd : SelfDualSimples C) (l : Fin 4 ≃ SimpleClass C)
    (lu : l 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ (signedDimensionField sd)=2)
    (root : (tensorCasimirPolynomial (signedTensor sd l)).eval 2=0) :
    ∃ (e : Fin 4 ≃ SimpleClass C) (s : ℤ) (Q : FixedQuotient) (r t : ℤ) (σ τ : ℂ ≃+* ℂ),
      e 0=fusionUnitClass ℂ ∧ (s=1 ∨ s= -1) ∧ signedTensor sd e=Q.tensor s ∧
      Q.Character (r:ℂ) (t:ℂ) ∧ (2+r^2+t^2=3 ∨ (2+r^2+t^2=6 ∧ fusionGlobalFPDim (C:=C) ℂ<234)) ∧
      (τ (σ (signedSquaredDimension sd))).re ≤ (σ (signedSquaredDimension sd)).re ∧
      1/(σ (signedSquaredDimension sd)).re+1/(τ (σ (signedSquaredDimension sd))).re=1/2-1/((2+r^2+t^2:ℤ):ℝ) :=
  (signed_casimir_two_analysis sd l lu ns degree root).2

/-- The unbounded part of Theorem 7.2. Every self-dual rank-four category
with quadratic signed dimension field and signed codegree two either has
a spherical structure or lies below the finite census cutoff. -/
theorem signed_casimir_two_cutoff (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ (signedDimensionField sd)=2)
    (root : (tensorCasimirPolynomial (signedTensor sd e)).eval 2=0) :
    fusionGlobalFPDim (C:=C) ℂ<1000 :=
  (signed_casimir_two_analysis sd e hu ns degree root).1

end CatLib.RankFour
