/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.SphericalCover.SignedNorm
public import CatLib.Classification.RankThree.Cubic.CyclotomicTrace

/-! # The signed and unsigned codegree ratios on a cubic spherical cover -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open IntermediateField Matrix CatLib.RankTwo CatLib.SelfDualSphericalization
open scoped Matrix IntermediateField
namespace CatLib.RankThree
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)

include hu in
omit [Fintype (SimpleClass C)] in
/-- Every conjugate of the signed cubic codegree is strictly positive. -/
theorem signedCodegree_positive (τ : ℂ ≃ₐ[ℚ] ℂ) :
    let d := τ (liftDimension sd e ⬝ᵥ liftDimension sd e)
    0 < d.re ∧ d.im = 0 := by
  let a := liftDimension sd e
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  have real (j) : ((τ (a j)).re : ℂ) = τ (a j) := by
    apply Complex.conj_eq_iff_re.mp
    rw [show a j = _ from (coverPivotal_dimension sd (positive sd (e j))).symm]
    exact sphericalDimension_galois_real _ (coverPivotal_spherical sd) τ _
  have eq : ((∑ j, (τ (a j)).re ^ 2 : ℝ) : ℂ) = τ (a ⬝ᵥ a) := by
    simp [dotProduct, ←pow_two, real]
  change 0 < (τ (a ⬝ᵥ a)).re ∧ _
  rw [← eq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  apply Finset.sum_pos' (fun j _ => sq_nonneg _)
  refine ⟨0, Finset.mem_univ _, ?_⟩
  have one : a 0 = 1 := liftDimension_unit sd e hu
  simp [one]

/-- The ratio of the signed and unsigned formal codegrees is an algebraic
integer for the actual cover of any self-dual rank-three category. -/
theorem signedCodegree_quotient_isIntegral :
    IsIntegral ℤ ((liftDimension sd e ⬝ᵥ liftDimension sd e) /
      (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let s (i : SimpleClass C) := (lift sd i.rep).1
  have eq := (signedGlobalDimension sd e).symm.trans
    (globalPivotalDimension_twice sd (coverPivotal sd) (coverPivotal_dimension sd) s)
  rw [mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) eq]
  exact dimension_quotient sd s

include hu in
/-- Inequality (2.13) and the signed reciprocal-square mass (2.14) of the
rank-three paper for the genuine cubic sphericalization. The signed
determinant is a positive integer multiple of the unsigned determinant. -/
theorem signedCodegree_ratio (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
    let a := liftDimension sd e
    ∃ b' c' : ℤ, b' ≤ P.b ∧ 0 < c' ∧ P.c ∣ c' ∧ (b':ℝ)/c' ≤ (P.b:ℝ)/P.c ∧
      ∀ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)),
      (∀ i (x : K), τ i x = σ i x) →
        (∑ i, (τ i (a ⬝ᵥ a))⁻¹ ^ 2) = 1-2*(b':ℂ)/c' := by
  intro K a
  let f0 := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  let f : K := AdjoinSimple.gen ℚ f0
  obtain ⟨field,degree⟩ := liftDimensionField_eq_fp sd e hu P hc ht
  have gen : K = adjoin ℚ (Set.range a) := field.symm
  have dg : Module.finrank ℚ K = 3 := by rw [gen]; exact degree
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [dg]; decide)
  let a' (j : Fin 3) : K := ⟨a j, by rw [gen]; exact subset_adjoin ℚ _ ⟨j,rfl⟩⟩
  let d : K := ∑ j, (a' j)^2
  have dv : (d : ℂ) = a ⬝ᵥ a := by simp [d, a', dotProduct, ← pow_two]
  have hi : IsIntegral ℤ ((d:ℂ)/(f:ℂ)) := by
    rw [dv]
    exact signedCodegree_quotient_isIntegral sd e
  have fnorm : Algebra.norm ℚ f = (P.c:ℚ) := P.codegree_norm hc (fp_codegree_root e P ht)
  have bpos : 0 < P.b := by
    rw [P.b_eq]
    positivity
  have cpos : 0 < P.c := by
    have b9 : 9 ≤ P.b := by rw [P.b_eq]; nlinarith [sq_nonneg ((P.l:ℤ)+P.m),sq_nonneg ((P.k:ℤ)+P.n)]
    linarith [P.c_lower]
  obtain ⟨σ₀,τ₀,h₀,_⟩ := three_complex_lifts K dg
  have pos (i) : 0 < (σ₀ i d).re ∧ (σ₀ i d).im = 0 := by
    rw [← h₀ i d, dv]
    exact signedCodegree_positive sd e hu (τ₀ i)
  obtain ⟨g, normg, gpos, factor, ge⟩ := signedNorm_multiple K d f hi cpos fnorm σ₀ pos
  let c (i j l : Fin 3) := signedCoefficient sd (e i) (e j) (e l)
  let b := 9+(c 2 2 1+c 1 1 1)^2+(c 1 1 2+c 2 2 2)^2
  have cb (i j t : Fin 3) : |c i j t| ≤ (selfDualTable P.k P.l P.m P.n i j t : ℤ) := by
    rw [← ht]
    exact (signedCoefficient_bounds sd _ _ _).1
  have upper : b ≤ P.b := signedTrace_le P (cb 1 1 2) (cb 2 2 1) (cb 1 1 1) (cb 2 2 2)
  have rcpos : (0:ℝ) < P.c := by exact_mod_cast cpos
  have rgpos : (0:ℝ) < g := by exact_mod_cast gpos
  have bound : (b:ℝ)/g ≤ (P.b:ℝ)/P.c :=
    (div_le_div_of_nonneg_right (by exact_mod_cast upper) rgpos.le).trans
      (div_le_div_of_nonneg_left (by exact_mod_cast bpos.le) rcpos (by exact_mod_cast ge))
  refine ⟨b,g,upper,gpos,factor,bound,?_⟩
  intro σ τ hτ
  have prod : (∏ i, τ i (a ⬝ᵥ a)) = (g:ℂ) := by
    simp_rw [← dv, hτ]
    rw [σ.prod_comp (fun s => s d), ← Algebra.norm_eq_prod_embeddings ℚ ℂ d, normg]
    norm_cast
  have ha := canonicalSignedCharacter sd e hu
  have hd := liftDimension_dot_ne_zero sd e
  have eq := ha.reciprocal_square_sum hd K gen σ τ hτ
  change (∑ i, (τ i (a ⬝ᵥ a))⁻¹ ^ 2) = 1-2*(∑ i, τ i (a ⬝ᵥ a))/(∏ i, τ i (a ⬝ᵥ a)) at eq
  rw [prod] at eq
  have trace : (∑ i, τ i (a ⬝ᵥ a)) = (b:ℂ) := ha.trace_codegree hd K gen σ τ hτ
  rwa [trace] at eq

attribute [local instance] centerRigid

/-- The remaining categorical inputs for the unique cubic table are the
cyclotomic induction traces, the sign trace, and the squared-twist sector
with its formal-codegree masses. The signed/unsigned comparison is supplied
by the dimension quotient of the actual category. -/
theorem cubic_classification_of_signed_sector (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let sd := selfDualSimples_of_table e hu ht
    let E := Cover sd
    letI : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass E)
    letI := fusionCategory_center ℂ E
    letI : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass (Center E))
    let p := coverPivotal sd
    let h := coverPivotal_spherical sd
    let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
    let a := liftDimension sd e
    let ν (r : ℕ) (b : Bool) (j : Fin 3) := normalizedInductionTrace p h r ((simpleClasses sd) (b,e j))
    (∀ r, 1 ≤ r → r ≤ 6 → ∀ b j, ν r b j ∈ indicatorField ℂ r) →
    (∀ r, 1 ≤ r → r ≤ 6 → ν r true 0 = -1) →
    ∀ (S : Finset (SimpleClass (Center E))), (∀ b ∈ S, centerTwistSquare p h b = 1) →
    ∀ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)), (∀ i (x : K), τ i x = σ i x) →
    ∑ b ∈ S, centerWeight p b =
      (1-2*(P.b:ℂ)/P.c + (∑ i, (τ i (a ⬝ᵥ a))⁻¹ ^ 2))/2 →
    P.k = 1 ∧ P.l = 1 ∧ P.m + P.n = 1 := by
  intro sd E p h K a ν fields sign S support σ τ hτ mass
  obtain ⟨b',c',_,_,_,bound,recip⟩ := signedCodegree_ratio sd e hu P hc ht
  apply cubic_classification_of_induction_fields P hc e hu ht fields sign S support b' c' bound
  rw [mass, recip σ τ hτ]
  push_cast
  rfl

end CatLib.RankThree
