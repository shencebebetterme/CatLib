/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:43:10 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedPerronBound

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CasimirNormalization
public import CatLib.Classification.RankThree.Quadratic.QuadraticEmbeddings
public import CatLib.FusionCategory.Dimension.CasimirSpectrum
public import CatLib.FusionCategory.Sphericalization.DimensionComparison
public import CatLib.Classification.RankFour.DualPairCodegreeBounds

/-! # Categorical inputs for the quadratic norm comparison -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib SelfDualSphericalization CatLib.CharacterProjector CatLib.FusionCenter
open Matrix Polynomial
open scoped Matrix Polynomial Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The Perron bound applies to every root of the ordinary Casimir
polynomial, even when distinct characters have the same formal codegree. -/
theorem ordinary_casimir_root_le (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) {z : ℂ} (root : (tensorCasimirPolynomial (ordinaryTensor e)).IsRoot z) :
    ‖z‖ ≤ fusionGlobalFPDim (C := C) ℂ := by
  let t := categoryTable ℂ e
  have fixed (i) : fusionDualClass ℂ (e i) = e i := by
    let := simple_rightDual ℂ (e i).rep
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (e i)))).symm
  have laws : t.Laws 0 id := by simpa [← hu,fixed,Function.id_def,t] using categoryTable_laws ℂ e
  let B := t.realCasimir.map Complex.ofReal
  have mat : B = CasimirSignBlocks.casimir (fun k => Matrix.of (fun i j => (ordinaryTensor e k i j : ℂ))) := by
    ext i j
    simp [B,FusionTable.realCasimir,CasimirSignBlocks.casimir,FusionTable.characterMatrix,
      Matrix.sum_apply,Matrix.mul_apply,t,ordinaryTensor]
  have h : B.charpoly.IsRoot z := mat ▸ root
  rw [← Matrix.charpoly_mulVecLin] at h
  obtain ⟨v,ev,ne⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr h).exists_hasEigenvector
  obtain ⟨d,p⟩ := laws.exists_dimensionCharacter
  rw [← categoryTable_globalFPDim ℂ e]
  exact norm_eigenvalue_le_of_positive_eigenvector t.realCasimir t.realCasimir_nonneg p.positive
    (laws.realCasimir_mulVec p) ne (Module.End.mem_eigenspace_iff.mp ev)

/-- The two ordinary codegrees complementary to the Perron orbit have
reciprocal sum at least 2/D. This allows either two rational characters
or a second quadratic orbit. -/
theorem ordinary_complementary_mass (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (f : Fin 4 → ℝ) (pf : ∀ i, 0 < f i)
    (roots : tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (X-Polynomial.C (f i : ℂ))) :
    1/f 0+1/f 1 ≤ 1-2/fusionGlobalFPDim (C := C) ℂ := by
  let D := fusionGlobalFPDim (C := C) ℂ
  have le (i : Fin 4) : f i ≤ D := by
    have root : (tensorCasimirPolynomial (ordinaryTensor e)).IsRoot (f i : ℂ) := by
      rw [roots,Polynomial.IsRoot,Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pf i)] using ordinary_casimir_root_le sd e hu root
  have sum := reciprocal_sum_of_real_roots _ (read_ordinaryTensor sd e hu)
    (ordinaryTensor_associative e) f pf roots
  simp only [Fin.sum_univ_four] at sum
  change _ ≤ 1-2/D
  rw [show 2/D = 1/D+1/D by ring]
  linarith only [sum,one_div_le_one_div_of_le (pf 2) (le 2),one_div_le_one_div_of_le (pf 3) (le 3)]

/-- The ordinary global FP dimension, even before a pivot is chosen, has
only positive real conjugates. -/
theorem globalFPDim_conjugate_positive (sd : SelfDualSimples C) (τ : ℂ ≃+* ℂ) :
    0 < (τ (fusionGlobalFPDim (C := C) ℂ : ℂ)).re ∧ (τ (fusionGlobalFPDim (C := C) ℂ : ℂ)).im = 0 := by
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let ρ := Complex.ofRealHom.comp χ
  have dim : codegree ρ = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [ρ,codegree]
  rw [← dim]
  exact InducedUnit.codegree_galois_positive ρ (fun i => congrArg ρ (GrothendieckRing.of_iso (sd i).some.symm)) τ

/-- All four conjugated Perron coordinates are real and nonzero; the
unit contributes one. Therefore even the smaller quadratic conjugate
of the global FP dimension is strictly larger than one. -/
theorem globalFPDim_conjugate_gt_one (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (τ : ℂ ≃+* ℂ) :
    1 < (τ (fusionGlobalFPDim (C := C) ℂ : ℂ)).re := by
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let ρ := τ.toRingHom.comp (Complex.ofRealHom.comp χ)
  let d (i : SimpleClass C) := ρ (GrothendieckRing.of i.rep)
  have un : d (fusionUnitClass ℂ) = 1 := by
    simp [d,GrothendieckRing.of_iso (fusionUnitClassRepIso (C := C) ℂ),GrothendieckRing.of_unit]
  have pr (i j) : d i*d j = ∑ k, (fusionMultiplicity ℂ i.rep j.rep k.rep : ℂ)*d k := by
    dsimp only [d]
    rw [← map_mul,← GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity,zsmul_eq_mul]
  have real (i) : ((d i).re : ℂ) = d i := by
    let := simple_rightDual ℂ i.rep
    apply Complex.conj_eq_iff_re.mp
    have conj := fusionCharacter_dual_conj d un pr i
    have fixed : fusionDualClass ℂ i = i := ((SimpleClass.of_rep _).symm.trans
      (SimpleClass.of_eq_iff.mpr (sd i))).symm
    exact conj.symm.trans (congrArg d fixed)
  have nz (i) : (d i).re ≠ 0 := by
    intro h
    have n := real i
    rw [h,Complex.ofReal_zero] at n
    have p : (χ (GrothendieckRing.of i.rep) : ℂ) ≠ 0 := by exact_mod_cast (pos i).ne'
    exact ((_root_.map_ne_zero τ).mpr p) n.symm
  rw [ModularDimension.globalFPDim_of_character χ pos,Complex.ofReal_sum,map_sum,Complex.re_sum,← e.sum_comp]
  have val (i) : (τ (((χ (GrothendieckRing.of i.rep))^2 : ℝ) : ℂ)).re = (d i).re^2 := by
    rw [Complex.ofReal_pow,map_pow]
    change ((d i)^2).re = _
    conv_lhs => rw [← real i,← Complex.ofReal_pow,Complex.ofReal_re]
  simp only [val,Fin.sum_univ_four,hu,un,Complex.one_re,one_pow]
  linarith only [sq_pos_of_ne_zero (nz (e 1)),sq_nonneg ((d (e 2)).re),sq_nonneg ((d (e 3)).re)]

/-- The positive integer norm and integer trace of the actual quotient
E/D in the two embeddings of the common quadratic field. The denominator
D remains the ordinary global FP dimension when the signed embedding is
chosen. -/
theorem quadratic_codegree_ratio_of_strict (sd : SelfDualSimples C) (gap : StrictPerronBounds sd)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (τ : ℂ ≃+* ℂ) (pair : ∀ z : K, ((Algebra.trace ℚ K z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z)
    (hD : (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K) (hE : σ (signedSquaredDimension sd) ∈ K) :
    let D := fusionGlobalFPDim (C := C) ℂ
    let D' := (τ (D : ℂ)).re
    let E := (σ (signedSquaredDimension sd)).re
    let E' := (τ (σ (signedSquaredDimension sd))).re
    ∃ k : ℕ, 0 < k ∧ E*E' = k*(D*D') ∧ (∃ z : ℤ, E/D+E'/D' = z) ∧
      0 < D' ∧ 0 < E ∧ 0 < E' ∧ E < D ∧ E' < D := by
  intro D D' E E'
  let x := (D : ℂ)
  let y := σ (signedSquaredDimension sd)
  obtain ⟨di,dp⟩ := globalFPDim_conjugate_positive sd τ
  obtain ⟨im₁,h₁,_⟩ := signed_dimension_perron_bound sd σ
  have h₁' := gap σ
  obtain ⟨im₂,h₂,_⟩ := signed_dimension_perron_bound sd (σ.trans τ.toRatAlgEquiv)
  have h₂' := gap (σ.trans τ.toRatAlgEquiv)
  have rx : (D' : ℂ) = τ x := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr dp)
  have ry : (E : ℂ) = y := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr im₁)
  have ry' : (E' : ℂ) = τ y := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr im₂)
  obtain ⟨z,n,ztr,nn⟩ := RankThree.quadratic_trace_norm_integers K pair (K.div_mem hE hD)
    (conjugate_perron_quotient sd σ)
  change (z:ℂ) = y/x+τ (y/x) at ztr
  change (n:ℂ) = y/x*τ (y/x) at nn
  rw [map_div₀,← rx,← ry',← ry] at ztr nn
  dsimp only [x] at ztr nn
  have rt : (z:ℝ) = E/D+E'/D' := by exact_mod_cast ztr
  have rn : (n:ℝ) = (E/D)*(E'/D') := by exact_mod_cast nn
  have d₀ : 0 < D := fusionGlobalFPDim_pos
  have d₁ : 0 < D' := di
  have e₀ : 0 < E := h₁
  have e₁ : 0 < E' := h₂
  have np : 0 < (n:ℝ) := rn ▸ mul_pos (div_pos e₀ d₀) (div_pos e₁ d₁)
  have ni : 0 < n := by exact_mod_cast np
  refine ⟨n.toNat,by omega,?_,⟨z,rt.symm⟩,d₁,e₀,e₁,h₁',h₂'⟩
  rw [show (n.toNat:ℝ) = n by exact_mod_cast Int.toNat_of_nonneg ni.le, rn]
  field_simp [d₀.ne',d₁.ne']

/-- The norm and trace comparison for a nonspherical category. -/
theorem quadratic_codegree_ratio (sd : SelfDualSimples C) (hs : ¬AdmitsSphericalStructure C)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (τ : ℂ ≃+* ℂ) (pair : ∀ z : K, ((Algebra.trace ℚ K z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z)
    (hD : (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K) (hE : σ (signedSquaredDimension sd) ∈ K) :
    let D := fusionGlobalFPDim (C := C) ℂ
    let D' := (τ (D : ℂ)).re
    let E := (σ (signedSquaredDimension sd)).re
    let E' := (τ (σ (signedSquaredDimension sd))).re
    ∃ k : ℕ, 0 < k ∧ E*E' = k*(D*D') ∧ (∃ z : ℤ, E/D+E'/D' = z) ∧
      0 < D' ∧ 0 < E ∧ 0 < E' ∧ E < D ∧ E' < D :=
  quadratic_codegree_ratio_of_strict sd (strictPerronBounds_of_nonspherical sd hs) σ K τ pair hD hE

/-- The small conjugate and the strict upper-root comparison used in
Theorems 7.2 and 7.12. The numerator and denominator here are the actual
categorical and Frobenius–Perron global dimensions. -/
theorem quadratic_upper_root_comparison_of_strict (sd : SelfDualSimples C) (gap : StrictPerronBounds sd)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (τ : ℂ ≃+* ℂ)
    (pair : ∀ z : K, ((Algebra.trace ℚ K z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z)
    (hD : (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K) (hE : σ (signedSquaredDimension sd) ∈ K)
    (upper : (τ (σ (signedSquaredDimension sd))).re ≤ (σ (signedSquaredDimension sd)).re) :
    let D := fusionGlobalFPDim (C := C) ℂ
    let D' := (τ (D : ℂ)).re
    let E := (σ (signedSquaredDimension sd)).re
    let E' := (τ (σ (signedSquaredDimension sd))).re
    let s₀ := E'/D'
    let p := 1/D+1/D'
    let q := 1/E+1/E'
    ∃ k : ℕ, 0 < k ∧ E*E' = k*(D*D') ∧ (k : ℝ) < s₀ ∧ s₀ < E' ∧
      s₀ = k*D/E ∧ IsIntegral ℤ (s₀ : ℂ) ∧ (∃ z : ℤ, s₀+k/s₀ = z) ∧
      k*q < p+(k-1)/D := by
  intro D D' E E' s p q
  obtain ⟨k,kpos,norm,tr,dp,ep,ep',ed,_⟩ := quadratic_codegree_ratio_of_strict sd gap σ K τ pair hD hE
  have pos : 0 < D := fusionGlobalFPDim_pos
  have kp : (0 : ℝ) < k := by exact_mod_cast kpos
  have ds : 1 < D' := globalFPDim_conjugate_gt_one sd e hu τ
  have seq : s = k*D/E := by
    change E'/D'=_
    apply (div_eq_div_iff dp.ne' ep.ne').mpr
    linear_combination norm
  have si : IsIntegral ℤ (s : ℂ) := by
    have hi := (conjugate_perron_quotient sd σ).map τ.toRingHom.toIntAlgHom
    change IsIntegral ℤ (τ (σ (signedSquaredDimension sd) / (D : ℂ))) at hi
    rw [map_div₀] at hi
    have er := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
      (signed_dimension_perron_bound sd (σ.trans τ.toRatAlgEquiv)).1)
    have dr := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (globalFPDim_conjugate_positive sd τ).2)
    change IsIntegral ℤ (((E'/D' : ℝ)):ℂ)
    rw [Complex.ofReal_div,show (E':ℂ) = _ from er,show (D':ℂ) = _ from dr]
    exact hi
  refine ⟨k,kpos,norm,?_,?_,seq,si,?_,reciprocal_mass_lt _ _ _ _ _ dp ep' upper ed norm⟩
  · rw [seq]
    exact (lt_div_iff₀ ep).mpr ((mul_lt_mul_of_pos_left ed kp))
  · change E'/D'<E'
    exact (div_lt_self ep' ds)
  · obtain ⟨z,hz⟩ := tr
    refine ⟨z,?_⟩
    have hq : (k:ℝ)/s = E/D := by rw [seq]; field_simp [kp.ne',pos.ne',ep.ne']
    rw [hq,add_comm]
    exact hz

/-- The upper-root comparison specialized to a nonspherical category. -/
theorem quadratic_upper_root_comparison (sd : SelfDualSimples C) (hs : ¬AdmitsSphericalStructure C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (τ : ℂ ≃+* ℂ)
    (pair : ∀ z : K, ((Algebra.trace ℚ K z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z)
    (hD : (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K) (hE : σ (signedSquaredDimension sd) ∈ K)
    (upper : (τ (σ (signedSquaredDimension sd))).re ≤ (σ (signedSquaredDimension sd)).re) :
    let D := fusionGlobalFPDim (C := C) ℂ
    let D' := (τ (D : ℂ)).re
    let E := (σ (signedSquaredDimension sd)).re
    let E' := (τ (σ (signedSquaredDimension sd))).re
    let s₀ := E'/D'
    let p := 1/D+1/D'
    let q := 1/E+1/E'
    ∃ k : ℕ, 0 < k ∧ E*E' = k*(D*D') ∧ (k : ℝ) < s₀ ∧ s₀ < E' ∧
      s₀ = k*D/E ∧ IsIntegral ℤ (s₀ : ℂ) ∧ (∃ z : ℤ, s₀+k/s₀ = z) ∧
      k*q < p+(k-1)/D :=
  quadratic_upper_root_comparison_of_strict sd (strictPerronBounds_of_nonspherical sd hs) e hu σ K τ pair hD hE upper

end CatLib.RankFour
