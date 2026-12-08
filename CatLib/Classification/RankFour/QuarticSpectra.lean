module

public import CatLib.TensorCategory.Basic

public import CatLib.NumberTheory.EmbeddingDeterminant
public import CatLib.Classification.RankFour.PerronField
public import CatLib.FusionCategory.Dimension.PerronField
public import CatLib.Classification.RankFour.QuarticField
public import CatLib.Classification.RankFour.QuarticSectorBound
public import CatLib.Classification.RankFour.QuadraticOrbitData

/-! # The ordinary and signed quartic spectra in a common numbering

The embeddings of the dimension field simultaneously enumerate both Casimir
spectra. The signed spectrum retains its algebraic multiplicities even when
the signed global dimension generates a proper subfield.
-/

@[expose] public section
noncomputable section

namespace CatLib.RankFour
open CategoryTheory CatLib SelfDualSphericalization Matrix Polynomial IntermediateField
open scoped Matrix Polynomial IntermediateField Classical
set_option backward.isDefEq.respectTransparency false

/-- A full orthogonal character table diagonalizes the Casimir. Its squared
 determinant is the product of the codegrees. -/
theorem tensor_charpoly_of_rows (t : SignedTensor) (a : Fin 4 → ℂ)
    (sym : ∀ i j k, t i j k = t i k j)
    (mult : ∀ i j, a i*a j = ∑ k, (t i j k : ℂ)*a k)
    (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)) (different : Function.Injective (fun i => τ i ∘ a))
    (nz : ∑ j, (a j)^2 ≠ 0) :
    tensorCasimirPolynomial t = ∏ i, (X-Polynomial.C (τ i (∑ j, (a j)^2))) ∧
      (Matrix.of (fun i j => τ i (a j))).det^2 = ∏ i, τ i (∑ j, (a j)^2) := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := fun i j => τ i (a j)
  let A (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun i j => (t k i j : ℂ))
  let g (i : Fin 4) := τ i (∑ j, (a j)^2)
  have prod (i j k) : M i j * M i k = ∑ l, (t j k l : ℂ)*M i l := by
    simpa [M] using congrArg (τ i) (mult j k)
  have ortho (i j) (h : i ≠ j) : M i ⬝ᵥ M j = 0 :=
    symmetric_table_characters_orthogonal (fun i j k => (t i j k : ℂ))
      (fun i j k => congrArg Int.cast (sym i j k)) (prod i) (prod j) (fun he => h (different he))
  have diag (i) : M i ⬝ᵥ M i = g i := by simp [M,g,dotProduct,pow_two]
  have gram : M*M.transpose = diagonal g := by
    ext i j
    change M i ⬝ᵥ M j = _
    by_cases h : i=j
    · subst j
      simp [diag]
    · simp [ortho i j h,h]
  have det : M.det ≠ 0 := by
    have he := congrArg Matrix.det gram
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal] at he
    exact left_ne_zero_of_mul (he ▸ Finset.prod_ne_zero_iff.mpr (fun i _ => (_root_.map_ne_zero _).mpr nz))
  have eig (k) : M*A k = diagonal (fun i => M i k)*M := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_apply,prod i k j]
    apply Finset.sum_congr rfl
    intro l _
    rw [show A k l j = (t k j l : ℂ) from congrArg Int.cast (sym k l j),mul_comm]
  have split := CasimirSignBlocks.character_casimir_charpoly A M (fun k i => M i k)
    (M.isUnit_iff_isUnit_det.mpr det.isUnit) (fun k => by ext i j; exact congrArg Int.cast (sym k j i)) eig
  refine ⟨by simpa [tensorCasimirPolynomial,A,M] using split,?_⟩
  change M.det^2 = ∏ i, g i
  simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,← pow_two] using congrArg Matrix.det gram

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)

omit [Fintype (SimpleClass C)] in
private theorem separating_perron_embeddings
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4) :
    ∃ τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ), (∀ x, τ 0 x = x) ∧
      Function.Injective (fun i => τ i (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  let a (i : Fin 4) := D
  have eq : Set.range a = {D} := by ext x; simp [a]
  have deg : Module.finrank ℚ (adjoin ℚ (Set.range a)) = Fintype.card (Fin 4) := by
    rw [eq,Fintype.card_fin]; exact degree
  obtain ⟨σ,distinct⟩ := separating_complex_automorphisms a deg
  let τ (i : Fin 4) := (σ i).trans (σ 0).symm
  refine ⟨τ,fun x => (σ 0).symm_apply_apply x,?_⟩
  intro i j h
  exact distinct (funext (fun _ => (σ 0).symm.injective h))

set_option maxHeartbeats 700000 in
/-- One set of complex automorphisms gives all four ordinary codegrees and
all four signed codegrees, with the identity embedding first. Their
quotient has positive square norm, as in the discriminant comparison of §9. -/
theorem quartic_casimir_spectra_of_full_degree (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4) :
    let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let E := signedSquaredDimension sd
    ∃ τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ), (∀ x, τ 0 x = x) ∧ Function.Injective (fun i => τ i D) ∧
      tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (X-Polynomial.C (τ i D)) ∧
      tensorCasimirPolynomial (signedTensor sd e) = ∏ i, (X-Polynomial.C (τ i E)) ∧
      ∃ h : ℤ, (∏ i, τ i (E/D)) = (h : ℂ)^2 ∧ h ≠ 0 := by
  intro D E
  obtain ⟨τ,id0,dist⟩ := separating_perron_embeddings (C := C) degree
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let d (i : Fin 4) := (χ (GrothendieckRing.of (e i).rep) : ℂ)
  let a (i : Fin 4) := positiveLiftDimension sd (e i)
  have sumD : ∑ i, (d i)^2 = D := by
    dsimp only [D]
    rw [ModularDimension.globalFPDim_of_character χ pos,Complex.ofReal_sum,← e.sum_comp]
    simp [d]
  have sumE : ∑ i, (a i)^2 = E := e.sum_comp (fun j => (positiveLiftDimension sd j)^2)
  have sym (i j k) : ordinaryTensor e i j k = ordinaryTensor e i k j := by
    dsimp only [ordinaryTensor, categoryTable]
    exact_mod_cast fusionMultiplicity_swap_last (e i).rep (e j).rep (e k).rep (sd (e i)).some
  have mult (i j) : d i*d j = ∑ k, (ordinaryTensor e i j k : ℂ)*d k := by
    let x := Complex.ofRealHom.comp χ
    change x (GrothendieckRing.of (e i).rep)*x (GrothendieckRing.of (e j).rep) = _
    rw [← map_mul,← GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ,← e.sum_comp]
    simp [ordinaryTensor,categoryTable,x,d,fusionMultiplicity,zsmul_eq_mul]
  have od : Function.Injective (fun i => τ i ∘ d) := by
    intro i j h
    apply dist
    change τ i D = τ j D
    rw [← sumD,map_sum,map_sum]
    exact Finset.sum_congr rfl fun k _ => by simpa only [map_pow,Function.comp_apply] using congrArg (·^2) (congrFun h k)
  have st : Function.Injective (fun i => τ i ∘ a) := by
    intro i j h
    let L := signedDimensionField sd
    have eq : (τ i).toAlgHom.comp L.val = (τ j).toAlgHom.comp L.val := by
      apply adjoin_algHom_ext ℚ
      rintro _ ⟨k,rfl⟩
      change τ i (positiveLiftDimension sd k) = τ j (positiveLiftDimension sd k)
      simpa [a] using congrFun h (e.symm k)
    exact dist (DFunLike.congr_fun eq ⟨D, perron_mem_signedDimensionField sd⟩)
  have nonD : D ≠ 0 := by dsimp only [D]; exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne'
  have nonE : E ≠ 0 := by
    rw [show E = categoricalDimOfIso ℂ (FusionCenter.simpleDoubleDualIso ℂ) from signedSquaredDimension_eq sd _]
    exact FusionCenter.categoricalDimOfIso_ne_zero ℂ _
  obtain ⟨ordinary,detD⟩ := tensor_charpoly_of_rows _ _ sym mult τ od (sumD.trans_ne nonD)
  have sm (i j) : a i*a j = ∑ k, (signedTensor sd e i j k : ℂ)*a k :=
    (positiveLiftDimension_mul sd (e i) (e j)).trans (e.sum_comp _).symm
  obtain ⟨signed,detE⟩ := tensor_charpoly_of_rows _ _ (fun i j k => signedCoefficient_swap_last sd (e i) (e j) (e k))
    sm τ st (sumE.trans_ne nonE)
  rw [sumD] at ordinary detD
  rw [sumE] at signed detE
  refine ⟨τ,id0,dist,ordinary,signed,?_⟩
  let K := ℚ⟮D⟯
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (degree ▸ by decide)
  have rank : Fintype.card (SimpleClass C) = 4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  have common : signedDimensionField sd = K := signedDimensionField_eq_perron sd (degree.trans rank.symm)
  have inA (i) : a i ∈ K := common ▸ (subset_adjoin ℚ _ (Set.mem_range_self (e i)) :
    a i ∈ signedDimensionField sd)
  have char : (categoryTable ℂ e).DimensionCharacter (fun i => χ (GrothendieckRing.of (e i).rep)) := by
    refine ⟨fun i => pos _,fun i j => ?_⟩
    apply Complex.ofReal_injective
    simpa [d,ordinaryTensor] using mult i j
  have inD (i) : d i ∈ K := by
    change (χ (GrothendieckRing.of (e i).rep) : ℂ) ∈ K
    rw [← char.fpDim_eq,categoryTable_fpDim]
    exact (perronField_of_full_degree (degree.trans rank.symm)).1 _
  have prodD : ∏ i, τ i D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (_root_.map_ne_zero _).mpr nonD
  have detnz : (Matrix.of (fun i j => τ i (d j))).det ≠ 0 := by
    intro h; exact prodD (by rw [← detD,h,zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨q,dets⟩ := embedding_determinants_ratio K degree τ a d inA inD detnz
  have val : (∏ i, τ i (E/D)) = (q : ℂ)^2 := by
    simp only [map_div₀,Finset.prod_div_distrib,← detE,← detD,← div_pow,dets]
  have int : IsIntegral ℤ (E/D) := conjugate_perron_quotient sd (AlgEquiv.refl)
  obtain ⟨h,he⟩ := integral_rational_square q val (IsIntegral.prod _ fun i _ => int.map ((τ i).toAlgHom.restrictScalars ℤ))
  have ne : ∏ i, τ i (E/D) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (_root_.map_ne_zero _).mpr (div_ne_zero nonE nonD)
  exact ⟨h,he,fun zero => ne (he.trans (by rw [zero]; norm_num))⟩

/-- The full-degree factorization also applies in a nonspherical category. -/
theorem quartic_casimir_spectra (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4)
    (_nonsph : ¬AdmitsSphericalStructure C) :
    let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let E := signedSquaredDimension sd
    ∃ τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ), (∀ x, τ 0 x = x) ∧ Function.Injective (fun i => τ i D) ∧
      tensorCasimirPolynomial (ordinaryTensor e) = ∏ i, (X-Polynomial.C (τ i D)) ∧
      tensorCasimirPolynomial (signedTensor sd e) = ∏ i, (X-Polynomial.C (τ i E)) ∧
      ∃ h : ℤ, (∏ i, τ i (E/D)) = (h : ℂ)^2 ∧ h ≠ 0 := by
  exact quartic_casimir_spectra_of_full_degree sd e degree

end CatLib.RankFour
