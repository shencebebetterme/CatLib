/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:38:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Spherical

/-! # How strong is the diagonal estimate?

A single monic integer polynomial annihilates the diagonal if the simple
dimension ratios are integral. This converse to the §8.2 argument explains
why a proof of the norm estimate needs independent mathematical input.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Limits FusionCenter Polynomial
open scoped TensorProduct
attribute [local instance 2000] Ring.toIntAlgebra

/-- An integral element of a possibly noncommutative ring has all its
powers in a fixed finitely generated abelian subgroup. In any number
field of scalars the integer coefficients have local bound one. -/
theorem boundedCoordinates_of_isIntegral (K : Type*) [Field K] [NumberField K]
    {A : Type*} [Ring A] [Module K A] {t : A} (h : IsIntegral ℤ t) :
    HasBoundedCoordinates K (fun n : ℕ ↦ t ^ n) := by
  obtain ⟨r, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h.fg_adjoin_singleton
  have mem (n : ℕ) : t ^ n ∈ Submodule.span ℤ (Set.range b) := by
    rw [hb]
    exact (Algebra.adjoin ℤ {t}).pow_mem (Algebra.self_mem_adjoin_singleton ℤ t) n
  choose c hc using fun n ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).mp (mem n)
  refine ⟨r, b, fun n i ↦ (c n i : K), fun n ↦ ?_, fun v i ↦ ⟨1, fun n ↦ ?_⟩⟩
  · simpa only [Int.cast_smul_eq_zsmul] using (hc n).symm
  · exact (isIntegral_iff_finitePlace_le_one _).mp (isIntegral_intCast _) v

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {V : C}
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Testing on the pairs of simple columns detects zero. -/
theorem blockAction_ext_zero (t : End (exteriorSquare ℂ V))
    (h : ∀ i j : SimpleClass C, blockAction ℂ i.rep j.rep V t = 0) : t = 0 := by
  obtain ⟨n, s, ⟨e⟩⟩ := exists_rep_decomposition ℂ V
  let W (i : Fin n) := (s i).rep
  let a (i) := biproduct.ι W i ≫ e.inv
  let b (i) := e.hom ≫ biproduct.π W i
  have tot : ∑ i, b i ≫ a i = 𝟙 V := by
    simp only [a, b, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π W _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  let P := exteriorSquare ℂ V
  let Q (i j : Fin n) : LinearTensorProduct ℂ C C := ⟨W i, W j⟩
  let x (i j) : Q i j ⟶ P := a i ⊗ₜ[ℂ] a j
  let y (i j) : P ⟶ Q i j := b i ⊗ₜ[ℂ] b j
  have hz (i j) : x i j ≫ t.asHom = 0 :=
    LinearMap.congr_fun (h (s i) (s j)) (a i ⊗ₜ[ℂ] a j)
  have dec : ∑ i, ∑ j, y i j ≫ x i j = 𝟙 P := by
    change ∑ i, ∑ j, (b i ≫ a i) ⊗ₜ[ℂ] (b j ≫ a j) = 𝟙 V ⊗ₜ[ℂ] 𝟙 V
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, tot]
  apply End.ext
  change t.asHom = 0
  rw [← Category.id_comp t.asHom, ← dec]
  simp only [Preadditive.sum_comp, Category.assoc, hz, Limits.comp_zero, Finset.sum_const_zero]

/-- A finite family of representations which jointly detect zero
also detects integrality. Multiply one monic annihilator per representation. -/
theorem isIntegral_of_jointly_faithful {A ι : Type*} [Ring A] [Fintype ι]
    {B : ι → Type*} [∀ i, Ring (B i)] (ρ : ∀ i, A →ₐ[ℤ] B i)
    (faith : ∀ a, (∀ i, ρ i a = 0) → a = 0) {a : A}
    (h : ∀ i, IsIntegral ℤ (ρ i a)) : IsIntegral ℤ a := by
  choose f hf hz using h
  refine ⟨∏ i, f i, monic_prod_of_monic _ _ (fun i _ ↦ hf i), faith _ (fun i ↦ ?_)⟩
  change ∀ i, aeval (ρ i a) (f i) = 0 at hz
  change ρ i (aeval a (∏ i, f i)) = 0
  rw [← aeval_algHom_apply]
  obtain ⟨g, hg⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  rw [hg, map_mul, hz, zero_mul]

variable (p : PivotalStructure C)

/-- The full action on a mixed block of distinct simples vanishes. -/
theorem diagonal_action_ne (i j : SimpleClass C) (hne : i ≠ j) (V : C) (D : ℂ) :
    blockAction ℂ i.rep j.rep V (diagonal ℂ p V D) = 0 := by
  have h : ¬ Nonempty (j.rep ≅ i.rep) := fun e ↦ hne (by simpa using (SimpleClass.of_eq_iff.mpr e).symm)
  apply TensorProduct.ext'
  intro x y
  rw [diagonal, blockAction_tmul, traceTensor_eq_sum ℂ p D
    (traceDual_traceDualBasis ℂ p (Module.finBasis ℂ (V ⟶ V)))]
  simp only [map_smul, map_sum, TensorProduct.map_tmul, Linear.leftComp_apply,
    LinearMap.zero_apply]
  rw [traceDual_off_diagonal ℂ p h
    (traceDual_traceDualBasis ℂ p (Module.finBasis ℂ (V ⟶ V))), smul_zero]

variable [Fintype (SimpleClass C)]

/-- Integral ratios give a monic annihilator for the entire diagonal,
including all off-diagonal blocks. -/
theorem diagonal_isIntegral (h : SphericalDivisibility p) (V : C) :
    IsIntegral ℤ (diagonal ℂ p V (sumSquares p)) := by
  apply isIntegral_of_jointly_faithful (A := End (exteriorSquare ℂ V)) (ι := SimpleClass C × SimpleClass C)
    (B := fun ij ↦ Module.End ℂ ((ij.1.rep ⟶ V) ⊗[ℂ] (ij.2.rep ⟶ V)))
    (fun ij ↦ (blockAction ℂ ij.1.rep ij.2.rep V).restrictScalars ℤ)
    (fun t ht ↦ blockAction_ext_zero t fun i j ↦ ht (i,j))
  rintro ⟨i, j⟩
  change IsIntegral ℤ (blockAction ℂ i.rep j.rep V (diagonal ℂ p V (sumSquares p)))
  by_cases he : i = j
  · subst j
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← map_pow, diagonal_sq, Algebra.smul_def, mul_one]
    exact ((h i.rep).pow 2).map (IsScalarTower.toAlgHom ℤ ℂ
      (Module.End ℂ ((i.rep ⟶ V) ⊗[ℂ] (i.rep ⟶ V))))
  · rw [diagonal_action_ne p i j he]
    exact isIntegral_zero

/-- Integral simple ratios bound the powers of the diagonal on every object. -/
theorem boundedDiagonal_of_sphericalDivisibility (h : SphericalDivisibility p) (V : C) :
    BoundedDiagonal p V (sumSquares p) := by
  let K : IntermediateField ℚ ℂ := ⊥
  let : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (IntermediateField.botEquiv ℚ ℂ).toLinearMap
      (IntermediateField.botEquiv ℚ ℂ).injective
  let : NumberField K := {}
  exact ⟨K, inferInstance, boundedCoordinates_of_isIntegral K (diagonal_isIntegral p h V)⟩

/-- The universal central estimate for a fixed pivot is equivalent to divisibility. -/
theorem centralBounds_iff : CentralBounds p ↔ SphericalDivisibility p :=
  ⟨sphericalDivisibility_of_central_bounds p,
    fun h Z _ ↦ boundedDiagonal_of_sphericalDivisibility p h Z.1⟩

end CatLib.Frobenius
