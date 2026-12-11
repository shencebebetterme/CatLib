module

public import CatLib.Modular.FormalCodegree
public import CatLib.Modular.CentralCharge
public import CatLib.Modular.RibbonTwistLevel
public import CatLib.FusionCategory.Indicators.TwistLevelField
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # The unnormalized categorical S-matrix (EGNO §§8.13–8.15)

We use the positive double braiding. The simple class dual to `i` is
`fusionDualClass ℂ i`. All dimensions here are ribbon dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory Matrix IntermediateField
open scoped ComplexConjugate Classical IntermediateField
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, (d i) ^ 2

/-- The character of a simple label has algebraic integer values on all simples. -/
theorem hopfLinkRatio_isIntegral (i j : L) : IsIntegral ℤ (S i j / d i) := by
  have h := grothendieck_character_isIntegral (hopfLinkCharacter r i) (GrothendieckRing.of j.rep)
  rw [hopfLinkCharacter_simple] at h
  simpa only [sMatrix_swap r j i, ribbonSimpleDimension] using h

/-- A common cyclotomic field for all categorical Hopf links. Use a common
period of the twists in the category and in its spherical center. -/
theorem sMatrix_cyclotomic :
    ∃ (n : ℕ) (ζ : ℂ), 0 < n ∧ IsPrimitiveRoot ζ n ∧ ∀ i j : L, S i j ∈ ℚ⟮ζ⟯ := by
  let := fusionCategory_center ℂ C
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let p := r.toBraidingTwist.toPivotal
  let u := ribbonCenterOfSpherical ℂ p r.isSpherical
  let n := ribbonTwistLevel r * ribbonTwistLevel u
  have hn : 0 < n := Nat.mul_pos (ribbonTwistLevel_pos r) (ribbonTwistLevel_pos u)
  have period := (ribbonTwistLevel_dvd_iff u n).mp (dvd_mul_left _ _)
  have base := (ribbonTwistLevel_dvd_iff r n).mp (dvd_mul_right _ _)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp _ hn.ne'
  refine ⟨n, ζ, hn, prim, fun i j ↦ ?_⟩
  let K := indicatorValueField ℂ n
  have lift : K ≤ ℚ⟮ζ⟯ := by
    apply adjoin_le_iff.mpr
    intro x hx
    obtain ⟨a, _, rfl⟩ := prim.eq_pow_of_pow_eq_one (show x ^ n = 1 from hx)
    exact ℚ⟮ζ⟯.pow_mem (mem_adjoin_simple_self ℚ ζ) a
  have dim (a : L) : d a ∈ K := by
    rw [simpleDimension_pivotal]
    exact pivotalDimension_mem_twistLevelField p r.isSpherical u
      (centerBraidingTwist_induced p) period a.rep
  have twist (a : L) : twistScalar ℂ r a ∈ K := subset_adjoin ℚ _ (base a)
  have nz (a : L) : twistScalar ℂ r a ≠ 0 :=
    (twistScalar_isOfFinOrder ℂ r a (Vafa.simpleTwist_isOfFinOrder ℂ r a)).isUnit.ne_zero
  apply lift
  rw [show S i j = _ from (eq_div_iff (mul_ne_zero (nz i) (nz j))).mpr
    ((mul_comm _ _).trans (sMatrix_balancing_sum r i j))]
  exact K.div_mem (K.sum_mem fun a _ ↦ K.mul_mem
    (K.mul_mem (K.natCast_mem _) (twist a)) (dim a)) (K.mul_mem (twist i) (twist j))

variable (hm : r.IsModular ℂ)
include hm

/-- EGNO 8.14.6 with the algebraic square, using the reality of ribbon dimensions. -/
theorem ribbonCodegree_isIntegral (i : L) : IsIntegral ℤ (D / d i ^ 2) := by
  have h := modular_codegree_isIntegral r hm i
  simpa only [Complex.ofReal_div, Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, ribbonSimpleDimension_real, ← sq] using h

/-- The modular case of EGNO 9.3.5, by multiplying the codegree by the dimension. -/
theorem modularDimension_div_simple (i : L) : IsIntegral ℤ (D / d i) := by
  have hi : IsIntegral ℤ (d i) := by
    rw [simpleDimension_pivotal]
    exact pivotalDimension_isIntegral ℂ _ _
  have nz : d i ≠ 0 := ribbonDimension_ne_zero r i
  rw [show D / d i = D / d i ^ 2 * d i by field_simp]
  exact (ribbonCodegree_isIntegral r hm i).mul hi

/-- Categorical orthogonality in the book's normalization. -/
theorem sMatrix_orthogonality (i j : L) :
    ∑ a : L, S i a * S (fusionDualClass ℂ j) a = if i = j then D else 0 := by
  have h := congrArg (fun m : Matrix L L ℂ ↦ m j i) (modular_sMatrix_conjTranspose_mul r hm)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    ribbonSimpleDimension_real, ← sq] at h
  simpa only [sMatrix_dual_left, sMatrix_swap r i, sMatrix_swap r j,
    mul_comm, eq_comm, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero] using h

/-- EGNO 8.20.16, with the denominator from the errata, for a complex modular
category. Divide each Hopf link by the dimensions of both of its labels. -/
theorem normalized_sMatrix_orthogonality (i j : L) :
    ∑ a : L, (d a) ^ 2 * (S a i / (d a * d i)) *
      (S (fusionDualClass ℂ a) j / (d (fusionDualClass ℂ a) * d j)) =
        if i = j then D / (d i) ^ 2 else 0 := by
  calc
    _ = (∑ a : L, S i a * S (fusionDualClass ℂ j) a) / (d i * d j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ribbonSimpleDimension_dual, sMatrix_dual_left, sMatrix_dual_left,
        sMatrix_swap r a i, sMatrix_swap r a j]
      have ha : d a ≠ 0 := ribbonDimension_ne_zero r a
      have hi : d i ≠ 0 := ribbonDimension_ne_zero r i
      have hj : d j ≠ 0 := ribbonDimension_ne_zero r j
      field_simp
    _ = _ := by
      rw [sMatrix_orthogonality r hm]
      by_cases h : i = j <;> simp [h, sq]

/-- EGNO 8.14.2. The square of S is the global dimension times charge conjugation. -/
theorem sMatrix_square (i j : L) :
    (S * S) i j = if i = fusionDualClass ℂ j then D else 0 := by
  rw [Matrix.mul_apply, ← sMatrix_orthogonality r hm, fusionDualClass_involutive]
  simp_rw [sMatrix_swap r j]

/-- EGNO 8.14.4 for the actual tensor multiplicities. The dual output
label implements conjugation, and the denominator is the simple dimension. -/
theorem categorical_verlinde (i j m : L) :
    D * (fusionMultiplicity ℂ i.rep j.rep m.rep : ℂ) =
      ∑ a : L, S i a * S j a * S (fusionDualClass ℂ m) a / d a := by
  let N (l : L) : ℂ := fusionMultiplicity ℂ i.rep j.rep l.rep
  have row (a : L) : S i a * S j a * S (fusionDualClass ℂ m) a / d a =
      ∑ l : L, N l * (S l a * S (fusionDualClass ℂ m) a) := by
    rw [sMatrix_swap r j a, sMatrix_product, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [N]
    have hn : d a ≠ 0 := ribbonDimension_ne_zero r a
    field_simp
  simp_rw [row]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sMatrix_orthogonality r hm]
  simp [N, mul_comm]

omit hm in
/-- EGNO 8.14.5 in intertwining form. CatLib stores the input simple in the
column of a fusion matrix. Thus the rows of `S` are left eigenvectors, even
before one assumes modularity to make the change of basis invertible. -/
theorem sMatrix_mul_fusionMatrix (i : L) :
    S * (Nat.castRingHom ℂ).mapMatrix (fusionMatrix ℂ i.rep) =
      diagonal (fun a => S i a / d a) * S := by
  ext a b
  rw [Matrix.mul_apply, diagonal_mul, div_mul_eq_mul_div]
  apply (eq_div_iff (show d a ≠ 0 from ribbonDimension_ne_zero r a)).mpr
  rw [sMatrix_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  change S a l * (fusionMultiplicity ℂ i.rep b.rep l.rep : ℂ) * d a = _
  rw [sMatrix_swap r a l, mul_comm (S l a)]

end CatLib.FusionCenter
