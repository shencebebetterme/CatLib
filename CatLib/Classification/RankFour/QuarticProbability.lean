/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:06:12 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticSpectra
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # Probability vectors of reciprocal quartic codegrees in §9 -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib FusionCenter SelfDualSphericalization Polynomial
open scoped IntermediateField Polynomial Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)

/-- The ordinary and signed weights are positive probability vectors with
an integral square norm ratio and the central squared-moment budgets. -/
theorem quartic_reciprocal_spectra_of_strict (hu : e 0 = fusionUnitClass ℂ)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4)
    (strict : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (σ (signedSquaredDimension sd)).re < fusionGlobalFPDim (C := C) ℂ) :
    let D := fusionGlobalFPDim (C := C) ℂ
    let E := signedSquaredDimension sd
    ∃ (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)) (p q : Fin 4 → ℝ) (h : ℕ),
      (∀ x, τ 0 x=x) ∧ Function.Injective (fun i => τ i (D:ℂ)) ∧
      tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (X-Polynomial.C (τ i (D:ℂ))) ∧
      tensorCasimirPolynomial (signedTensor sd e) = ∏ i, (X-Polynomial.C (τ i E)) ∧
      p 0 = 1/D ∧ (∀ i, (p i : ℂ) = (τ i (D : ℂ))⁻¹ ∧ (q i : ℂ) = (τ i E)⁻¹) ∧
      (∀ i, 0 < p i ∧ 0 < q i ∧ p 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      0 < h ∧ (∏ i, p i) = (h : ℝ)^2 * ∏ i, q i ∧
      let total := (∑ i, (p i)^2) + ∑ i, (q i)^2
      total ≤ 7/8 ∧ ((Real.sqrt 2 : ℂ) ∉ signedDimensionField sd → total ≤ 4/5) := by
  classical
  intro D E
  obtain ⟨τ,id0,distinct,ordinary,signed,m,norm,mn⟩ := quartic_casimir_spectra_of_full_degree sd e degree
  let f (i : Fin 4) := (τ i (D : ℂ)).re
  let g (i : Fin 4) := (τ i E).re
  have F (i) := globalFPDim_conjugate_positive sd (τ i).toRingEquiv
  let s := FusionCenter.simpleDoubleDualIso (C := C) ℂ
  have G (i : Fin 4) := IntrinsicSphericalization.conjugate_intrinsicDimension_bounds s (τ i)
  simp only [← signedSquaredDimension_eq sd s] at G
  have real {z : ℂ} (im : z.im=0) : (z.re : ℂ) = z :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr im)
  have fr (i) : (f i : ℂ) = τ i (D : ℂ) := real (F i).2
  have gr (i) : (g i : ℂ) = τ i E := (G i).1
  have pf (i) : 0 < f i := (F i).1
  have pg (i) : 0 < g i := (G i).2.1
  have rootF : tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (X-Polynomial.C (f i : ℂ)) := by simpa only [fr] using ordinary
  have rootG : tensorCasimirPolynomial (signedTensor sd e) = ∏ i, (X-Polynomial.C (g i : ℂ)) := by simpa only [gr] using signed
  let p (i : Fin 4) := 1/f i
  let q (i : Fin 4) := 1/g i
  have f0 : f 0 = D := by simp [f,id0]
  refine ⟨τ,p,q,m.natAbs,id0,distinct,ordinary,signed,by simp [p,f0],fun i => by simp [p,q,one_div,fr,gr],fun i =>
    ⟨one_div_pos.mpr (pf i),one_div_pos.mpr (pg i),?_⟩,
    reciprocal_sum_of_real_roots _ (read_ordinaryTensor sd e hu) (ordinaryTensor_associative e) f pf rootF,
    reciprocal_sum_of_real_roots _ (read_signedTensor sd e hu) (signedTensor_associative sd e) g pg rootG,
    Int.natAbs_pos.mpr mn,?_,?_⟩
  · change 1/f 0 < 1/g i
    rw [f0]
    exact one_div_lt_one_div_of_lt (pg i) (strict (τ i))
  · have nr : ∏ i, (g i/f i) = (m : ℝ)^2 := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_prod,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_intCast,
        fr,gr,map_div₀] using norm
    rw [show (m.natAbs : ℝ)^2 = (m : ℝ)^2 by simpa only [Int.cast_pow,Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) (show (m.natAbs : ℤ)^2 = m^2 by rw [Int.natCast_natAbs,sq_abs]),← nr,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by dsimp [p,q]; field_simp [(pg i).ne']
  · let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
    let := fusionCategory_center ℂ (Cover sd)
    let : Finite (SimpleClass (CategoryTheory.Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k := ℂ)
    let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center (Cover sd)))
    have rank : Fintype.card (SimpleClass C) = 4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
    have deg : Module.finrank ℚ (signedDimensionField sd) = 4 := by
      rw [signedDimensionField_eq_perron sd (degree.trans rank.symm)]; exact degree
    have bound := quartic_casimir_moment_budget sd e deg
    have rewriteMoment (t : SignedTensor) (v : Fin 4 → ℝ) (hv : ∀ i, 0 < v i)
        (poly : tensorCasimirPolynomial t = ∏ i, (X-Polynomial.C (v i : ℂ))) :
        reciprocalSquareMoment (tensorCasimirPolynomial t) = ((∑ i, (1/v i)^2 : ℝ) : ℂ) := by
      rw [poly,reciprocalSquareMoment_roots _ (fun i => by exact_mod_cast (hv i).ne')]
      simp [one_div]
    simpa only [rewriteMoment _ f pf rootF,rewriteMoment _ g pg rootG,Complex.add_re,Complex.ofReal_re,p,q] using bound

/-- Nonspherical categories satisfy the strict Perron inequality at every embedding. -/
theorem quartic_reciprocal_spectra (hu : e 0 = fusionUnitClass ℂ)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4)
    (ns : ¬AdmitsSphericalStructure C) :
    let D := fusionGlobalFPDim (C := C) ℂ
    let E := signedSquaredDimension sd
    ∃ (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)) (p q : Fin 4 → ℝ) (h : ℕ),
      (∀ x, τ 0 x=x) ∧ Function.Injective (fun i => τ i (D:ℂ)) ∧
      tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (X-Polynomial.C (τ i (D:ℂ))) ∧
      tensorCasimirPolynomial (signedTensor sd e) = ∏ i, (X-Polynomial.C (τ i E)) ∧
      p 0 = 1/D ∧ (∀ i, (p i : ℂ) = (τ i (D : ℂ))⁻¹ ∧ (q i : ℂ) = (τ i E)⁻¹) ∧
      (∀ i, 0 < p i ∧ 0 < q i ∧ p 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      0 < h ∧ (∏ i, p i) = (h : ℝ)^2 * ∏ i, q i ∧
      let total := (∑ i, (p i)^2) + ∑ i, (q i)^2
      total ≤ 7/8 ∧ ((Real.sqrt 2 : ℂ) ∉ signedDimensionField sd → total ≤ 4/5) :=
  quartic_reciprocal_spectra_of_strict sd e hu degree (fun σ => (conjugate_signed_dimension_bounds sd σ ns).2.2)

/-- The reciprocal moment and norm data alone. -/
theorem quartic_reciprocal_data (hu : e 0 = fusionUnitClass ℂ)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4)
    (ns : ¬AdmitsSphericalStructure C) :
    let D := fusionGlobalFPDim (C := C) ℂ
    let E := signedSquaredDimension sd
    ∃ (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)) (p q : Fin 4 → ℝ) (h : ℕ),
      p 0 = 1/D ∧ (∀ i, (p i : ℂ) = (τ i (D : ℂ))⁻¹ ∧ (q i : ℂ) = (τ i E)⁻¹) ∧
      (∀ i, 0 < p i ∧ 0 < q i ∧ p 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      0 < h ∧ (∏ i, p i) = (h : ℝ)^2 * ∏ i, q i ∧
      let total := (∑ i, (p i)^2) + ∑ i, (q i)^2
      total ≤ 7/8 ∧ ((Real.sqrt 2 : ℂ) ∉ signedDimensionField sd → total ≤ 4/5) := by
  obtain ⟨τ,p,q,h,_,_,_,_,rest⟩ := quartic_reciprocal_spectra sd e hu degree ns
  exact ⟨τ,p,q,h,rest⟩

end CatLib.RankFour
