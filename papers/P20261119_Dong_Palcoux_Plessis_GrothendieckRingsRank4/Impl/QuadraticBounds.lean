/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DimensionCutoff
public import CatLib.Classification.RankFour.QuadraticChart
public import CatLib.Classification.RankFour.QuadraticRepeatedFive
public import CatLib.FusionCategory.Sphericalization.DimensionComparison
public import CatLib.Classification.RankFour.QuadraticOrbitData

/-! # The quadratic dimension bounds of §§7 and 10

The integral norm and trace of the dimension quotient and the ordinary and
signed reciprocal-square moments bound the dimension and hence the fusion
coefficients entering the finite census.
-/

@[expose] public section
namespace Papers.RankFour

open CategoryTheory CatLib CatLib.RankFour
open CatLib.SelfDualSphericalization CatLib.FusionCenter
open scoped Polynomial

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The integer bound shared by the two surviving field degrees in §10. -/
theorem census_cutoff (hr : Fintype.card (SimpleClass C) = 4)
    (hD : fusionGlobalFPDim (C := C) ℂ < 1000) :
    ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 :=
  category_multiplicities_le_31 hr hD

/-- The norm-ratio branch of Theorem 7.12, with the actual global dimension
and tensor multiplicities. -/
theorem quadratic_nonunit_norm_census (hr : Fintype.card (SimpleClass C) = 4)
    (E N L p q t u v : ℝ) (h : ℕ)
    (hE : 0 < E) (hN : 0 < N)
    (hL : 100 ≤ L) (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1)
    (hh : 2 ≤ h) (integralTrace : ∃ z : ℤ, t+h/t = z)
    (ratio : t*fusionGlobalFPDim (C := C) ℂ = E)
    (norm : N*(p-1/fusionGlobalFPDim (C := C) ℂ) = fusionGlobalFPDim (C := C) ℂ)
    (order : h*N ≤ E^2) (mass : q = t/h*p+(1-t^2/h)/E)
    (ordinary : p^2+(1-p)^2/2-2/N ≤ u) (signed : v = pairMoment q-2/(h*N)-2/L)
    (moment : u+v-1 ≤ (1+Real.sqrt (3*(E-1)))/E) :
    fusionGlobalFPDim (C := C) ℂ < 1000 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 := by
  have cutoff := quadratic_dimension_lt_1000_of_norm_ratio _ E N L p q t u v h
    (fusionGlobalFPDim_pos (C := C)) hE hN hL
    hp hp' ht ht' hh integralTrace ratio norm order mass ordinary signed moment
  exact ⟨cutoff, census_cutoff hr cutoff⟩

/-- In a rank-four self-dual category, an actual factorization of a
Casimir polynomial computes its reciprocal moment, including repeated roots. -/
theorem moment_of_roots (t : SignedTensor) (f : Fin 4 → ℝ) (pos : ∀ i, 0 < f i)
    (roots : tensorCasimirPolynomial t = ∏ i, (Polynomial.X-Polynomial.C (f i : ℂ))) :
    (reciprocalSquareMoment (tensorCasimirPolynomial t)).re = ∑ i, (1/f i)^2 := by
  rw [roots,reciprocalSquareMoment_roots _ (fun i => by exact_mod_cast (pos i).ne')]
  rw [← Complex.ofReal_re (∑ i, (1/f i)^2)]
  simp [one_div]

section Roots
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

/-- The norm-ratio conclusion of Theorem 7.12 on actual quadratic
codegree orbits. The field inputs specify the orbit, integral norm and
trace, and the lower bound on the complementary signed product. The
reciprocal normalization and moment bounds follow from the category. -/
theorem quadratic_census_from_roots (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hs : ¬ AdmitsSphericalStructure C) (f g : Fin 4 → ℝ)
    (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (fp : f 0 = fusionGlobalFPDim (C := C) ℂ) (dim : g 0 = (σ (signedSquaredDimension sd)).re)
    (ordinary : tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (Polynomial.X-Polynomial.C (f i : ℂ)))
    (signedPoly : tensorCasimirPolynomial (signedTensor sd e) = ∏ i, (Polynomial.X-Polynomial.C (g i : ℂ)))
    (larger : g 1 ≤ g 0)
    (h : ℕ) (cases : 2 ≤ h ∨ 100 ≤ f 2*f 3) (norm : g 0*g 1 = h*(f 0*f 1))
    (tr : ∃ z : ℤ, g 0/f 0+g 1/f 1 = z) (short : 100 ≤ g 2*g 3) :
    fusionGlobalFPDim (C := C) ℂ < 1000 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let t := g 0/f 0
  let p := 1/f 0+1/f 1
  let q := 1/g 0+1/g 1
  let u := (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
  let v := (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re
  have fsum := reciprocal_sum_of_real_roots _ (read_ordinaryTensor sd e hu) (ordinaryTensor_associative e) f pf ordinary
  have gsum := reciprocal_sum_of_real_roots _ (read_signedTensor sd e hu) (signedTensor_associative sd e) g pg signedPoly
  have signed := conjugate_signed_dimension_bounds sd σ hs
  have hr : Fintype.card (SimpleClass C) = 4 := by simpa using (Fintype.card_congr e).symm
  have mo := casimir_second_moment sd e hu σ
  change (σ (signedSquaredDimension sd)).re*(u+v-1) ≤ _ at mo
  rw [← dim] at mo
  have hf := moment_of_roots _ _ pf ordinary
  have hg := moment_of_roots _ _ pg signedPoly
  change u = _ at hf
  change v = _ at hg
  simp only [Fin.sum_univ_four] at fsum gsum hf hg
  have tpos : 0 < t := div_pos (pg 0) (pf 0)
  have hn : (h:ℝ) = g 0*g 1/(f 0*f 1) := (eq_div_iff (mul_pos (pf 0) (pf 1)).ne').mpr norm.symm
  have pn : 0 < p := add_pos (one_div_pos.mpr (pf 0)) (one_div_pos.mpr (pf 1))
  have pt : p < 1 := by dsimp [p]; linarith only [fsum,one_div_pos.mpr (pf 2),one_div_pos.mpr (pf 3)]
  have om : p^2+(1-p)^2/2-2/(f 0*f 1) ≤ u := by
    have tail : 1-p = 1/f 2+1/f 3 := by dsimp [p]; linarith only [fsum]
    rw [tail,hf]
    dsimp only [p]
    rw [show 2/(f 0*f 1) = 2*(1/f 0)*(1/f 1) by ring]
    nlinarith only [sq_nonneg (1/f 2-1/f 3)]
  have sm : v = pairMoment q-2/(h*(f 0*f 1))-2/(g 2*g 3) := by
    have tail : 1-q = 1/g 2+1/g 3 := by dsimp [q]; linarith only [gsum]
    rw [pairMoment,tail,← norm,hg]
    dsimp [q]
    ring
  have th : t*(f 0) = g 0 := div_mul_cancel₀ _ (pf 0).ne'
  have smass : q = t/h*p+(1-t^2/h)/g 0 := by
    dsimp only [q,t,p]
    rw [hn]
    field_simp [(pf 0).ne',(pf 1).ne',(pg 0).ne',(pg 1).ne']
    ring
  have ratioTrace : ∃ z : ℤ, t+h/t=z := by
    obtain ⟨z,hz⟩ := tr
    refine ⟨z,?_⟩
    rw [← hz,hn]
    dsimp only [t]
    field_simp [(pf 0).ne',(pf 1).ne',(pg 0).ne']
  have tl : t < 1 := (div_lt_one (pf 0)).mpr (by rw [dim,fp]; exact signed.2.2)
  have den : (f 0*f 1)*(p-1/f 0) = f 0 := by dsimp [p]; field_simp [(pf 0).ne',(pf 1).ne']; ring
  have order : (h:ℝ)*(f 0*f 1) ≤ (g 0)^2 := by rw [← norm,pow_two]; exact mul_le_mul_of_nonneg_left larger (pg 0).le
  have mom : u+v-1 ≤ (1+Real.sqrt (3*(g 0-1)))/g 0 :=
    (le_div_iff₀ (pg 0)).mpr ((le_of_eq (mul_comm ..)).trans mo)
  have cut : f 0 < 1000 := by
    by_cases hh : 2 ≤ h
    · exact quadratic_dimension_lt_1000_of_norm_ratio (f 0) (g 0) (f 0*f 1) (g 2*g 3)
        p q t u v h (pf 0) (pg 0) (mul_pos (pf 0) (pf 1)) short pn pt tpos tl
        hh ratioTrace th den order smass om sm mom
    have hp0 : h ≠ 0 := by
      intro zero
      simp only [zero,Nat.cast_zero,zero_mul] at norm
      exact (mul_pos (pg 0) (pg 1)).ne' norm
    have ho : h = 1 := by omega
    have long := cases.resolve_left hh
    simp only [ho,Nat.cast_one,one_mul,div_one] at ratioTrace smass sm order
    obtain ⟨z,hz⟩ := ratioTrace
    have gt : 2 < t+1/t := by
      apply (mul_lt_mul_iff_left₀ tpos).mp
      rw [add_mul,div_mul_cancel₀ _ tpos.ne']
      nlinarith [sq_pos_of_pos (sub_pos.mpr tl)]
    have three : (3:ℝ) ≤ t+1/t := by
      rw [hz] at gt ⊢
      have zh : (2:ℤ) < z := by exact_mod_cast gt
      exact_mod_cast (show (3:ℤ) ≤ z by omega)
    have cap : t ≤ 382/1000 := by
      by_contra! high
      have mul := mul_le_mul_of_nonneg_right three tpos.le
      rw [add_mul,div_mul_cancel₀ _ tpos.ne'] at mul
      nlinarith only [mul, mul_pos (sub_pos.mpr high) (by linarith only [tl] : 0 < 3-t-382/1000)]
    have exactU : u = pairMoment p-2/(f 0*f 1)-2/(f 2*f 3) := by
      have tail : 1-p=1/f 2+1/f 3 := by dsimp [p]; linarith only [fsum]
      rw [pairMoment,tail,hf]
      dsimp [p]
      ring
    let row : QuadraticChart.Row := ⟨true,1000,1,0,1,[60,190,360,382]⟩
    have rmem : row ∈ QuadraticChart.rows := by decide
    have rcap : row.cap = 382/1000 := by norm_num [row, QuadraticChart.Row.cap, QuadraticChart.lastEndpoint]
    apply QuadraticChart.dimension_lt_of_row row rmem (f 0) (g 0) (f 0*f 1) (g 2*g 3) p q t u v
      (pf 0) (pg 0) (mul_pos (pf 0) (pf 1)) short pn pt.le tpos (by linarith only [cap])
      (by rw [rcap]; push_cast; exact cap) th den smass sm mom
    · simpa [row] using order
    · norm_num [row]
    · simpa [row] using pt.le
    · change pairMoment p-1/50 ≤ u+2/(f 0*f 1)
      have tailBound : 2/(f 2*f 3) ≤ 2/100 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) long
      linarith only [tailBound,exactU]
  rw [fp] at cut
  exact ⟨cut,census_cutoff hr cut⟩

/-- The nonunit norm-ratio case allows an arbitrary ordinary
complementary product. -/
theorem quadratic_nonunit_norm_census_from_roots (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hs : ¬ AdmitsSphericalStructure C) (f g : Fin 4 → ℝ) (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (fp : f 0 = fusionGlobalFPDim (C := C) ℂ) (dim : g 0 = (σ (signedSquaredDimension sd)).re)
    (ordinary : tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (Polynomial.X-Polynomial.C (f i : ℂ)))
    (signedPoly : tensorCasimirPolynomial (signedTensor sd e) = ∏ i, (Polynomial.X-Polynomial.C (g i : ℂ)))
    (larger : g 1 ≤ g 0) (h : ℕ) (hh : 2 ≤ h) (norm : g 0*g 1 = h*(f 0*f 1))
    (tr : ∃ z : ℤ, g 0/f 0+g 1/f 1 = z) (short : 100 ≤ g 2*g 3) :
    fusionGlobalFPDim (C := C) ℂ < 1000 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 :=
  quadratic_census_from_roots sd e hu σ hs f g pf pg fp dim ordinary signedPoly larger h
    (Or.inl hh) norm tr short

/-- In a common quadratic field the two embeddings supply the integer
trace and norm ratio automatically. An unequal norm or a long ordinary
complementary pair suffices once the signed complementary pair is long. -/
theorem quadratic_census_of_common_field (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hs : ¬ AdmitsSphericalStructure C) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (τ : ℂ ≃+* ℂ) (pair : ∀ z : K, ((Algebra.trace ℚ K z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z)
    (hD : (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K) (hE : σ (signedSquaredDimension sd) ∈ K)
    (f g : Fin 4 → ℝ) (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (fp : f 0 = fusionGlobalFPDim (C := C) ℂ) (fp' : f 1 = (τ (f 0 : ℂ)).re)
    (dim : g 0 = (σ (signedSquaredDimension sd)).re)
    (dim' : g 1 = (τ (σ (signedSquaredDimension sd))).re)
    (ordinary : tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (Polynomial.X-Polynomial.C (f i : ℂ)))
    (signedPoly : tensorCasimirPolynomial (signedTensor sd e) = ∏ i, (Polynomial.X-Polynomial.C (g i : ℂ)))
    (larger : g 1 ≤ g 0) (cases : g 0*g 1 ≠ f 0*f 1 ∨ 100 ≤ f 2*f 3)
    (long : 100 ≤ g 2*g 3) :
    fusionGlobalFPDim (C := C) ℂ < 1000 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 := by
  obtain ⟨h,pos,norm,tr,_⟩ := quadratic_codegree_ratio sd hs σ K τ pair hD hE
  rw [← fp,← fp',← dim,← dim'] at norm tr
  apply quadratic_census_from_roots sd e hu σ hs f g pf pg fp dim ordinary signedPoly larger h _ norm tr long
  apply cases.imp_left
  intro ne
  by_contra! small
  obtain rfl : h=1 := by omega
  exact ne (by simpa using norm)

end Roots

end Papers.RankFour
