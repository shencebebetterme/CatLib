/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Inertia of symmetric matrices

The spectral counts are the maximal dimensions of definite subspaces.
This gives Sylvester’s law, including integral changes of coordinates,
and additivity for block sums.
-/

@[expose] public section
namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The number `σ₊(B)` of positive eigenvalues of a real square matrix `B`, counted with
multiplicity: the number of positive real roots of its characteristic polynomial. -/
noncomputable def posInertia (B : Matrix n n ℝ) : ℕ :=
  (B.charpoly.roots.filter fun x => 0 < x).card

/-- The number `σ₋(B)` of negative eigenvalues of a real square matrix `B`, counted with
multiplicity: the number of negative real roots of its characteristic polynomial. -/
noncomputable def negInertia (B : Matrix n n ℝ) : ℕ :=
  (B.charpoly.roots.filter fun x => x < 0).card

/-- The signature `σ(B) = σ₊(B) - σ₋(B)` of a real square matrix: the number of its positive
eigenvalues minus the number of its negative eigenvalues, counted with multiplicity. -/
noncomputable def signature (B : Matrix n n ℝ) : ℤ :=
  (B.posInertia : ℤ) - (B.negInertia : ℤ)

open scoped InnerProductSpace
/-- For a symmetric real matrix, the positive inertia is the number of positive eigenvalues. -/
theorem posInertia_eq_card_of_isHermitian {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B.posInertia = Fintype.card {i // 0 < hB.eigenvalues i} := by
  unfold posInertia
  rw [hB.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, CompTriple.comp_eq]
  rw [Multiset.filter_map, Multiset.card_map, Fintype.card_subtype]
  rfl

/-- For a symmetric real matrix, the negative inertia is the number of negative eigenvalues. -/
theorem negInertia_eq_card_of_isHermitian {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B.negInertia = Fintype.card {i // hB.eigenvalues i < 0} := by
  unfold negInertia
  rw [hB.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, CompTriple.comp_eq]
  rw [Multiset.filter_map, Multiset.card_map, Fintype.card_subtype]
  rfl

/-- The characteristic polynomial of `-B` is `(-1) ^ n * χ_B(-X)`. -/
theorem charpoly_neg_eq (B : Matrix n n ℝ) :
    (-B).charpoly = (-1) ^ Fintype.card n * B.charpoly.comp (-Polynomial.X) := by
  have h1 : B.charpoly.comp (-Polynomial.X)
      = ((charmatrix B).map (Polynomial.compRingHom (-Polynomial.X))).det :=
    RingHom.map_det (Polynomial.compRingHom (-Polynomial.X)) (charmatrix B)
  have h2 : (charmatrix B).map (Polynomial.compRingHom (-Polynomial.X)) = -charmatrix (-B) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Polynomial.compRingHom]
      ring
    · simp [hij, Polynomial.compRingHom]
  rw [h1, h2, det_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp [charpoly]

/-- The negative inertia of `B` is the positive inertia of `-B`. -/
theorem negInertia_eq_posInertia_neg (B : Matrix n n ℝ) : B.negInertia = (-B).posInertia := by
  unfold negInertia posInertia
  rw [charpoly_neg_eq]
  have hu : ((-1 : Polynomial ℝ) ^ Fintype.card n) = Polynomial.C ((-1 : ℝ) ^ Fintype.card n) := by
    simp
  rw [hu, Polynomial.roots_C_mul _ (pow_ne_zero _ (by norm_num)), Polynomial.roots_comp_neg_X,
    Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  simp

/-- The positive inertia of `B` is the negative inertia of `-B`. -/
theorem posInertia_eq_negInertia_neg (B : Matrix n n ℝ) : B.posInertia = (-B).negInertia := by
  rw [negInertia_eq_posInertia_neg, neg_neg]

/-- The signature changes sign when the matrix does. -/
theorem signature_neg (B : Matrix n n ℝ) : (-B).signature = -B.signature := by
  unfold signature
  rw [← negInertia_eq_posInertia_neg, ← posInertia_eq_negInertia_neg]
  ring

/-- The positive inertia of a diagonal matrix is the number of its positive diagonal entries. -/
theorem posInertia_diagonal (d : n → ℝ) :
    (diagonal d).posInertia = Fintype.card {i // 0 < d i} := by
  unfold posInertia
  rw [charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C]
  rw [Fintype.card_subtype, Multiset.bind_singleton, Multiset.filter_map, Multiset.card_map]
  rfl

/-- The negative inertia of a diagonal matrix is the number of its negative diagonal entries. -/
theorem negInertia_diagonal (d : n → ℝ) :
    (diagonal d).negInertia = Fintype.card {i // d i < 0} := by
  unfold negInertia
  rw [charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C]
  rw [Fintype.card_subtype, Multiset.bind_singleton, Multiset.filter_map, Multiset.card_map]
  rfl

/-- Positive and negative inertia together are at most the size of the matrix. -/
theorem posInertia_add_negInertia_le (B : Matrix n n ℝ) :
    B.posInertia + B.negInertia ≤ Fintype.card n := by
  unfold posInertia negInertia
  have h := Polynomial.card_roots' B.charpoly
  rw [charpoly_natDegree_eq_dim] at h
  have hdisj : (B.charpoly.roots.filter fun x => 0 < x) + (B.charpoly.roots.filter fun x => x < 0)
      ≤ B.charpoly.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
    by_cases h1 : 0 < a
    · have h2 : ¬ a < 0 := not_lt.2 h1.le
      simp [h1, h2]
    · simp only [h1, ite_false, zero_add]
      split_ifs <;> simp
  calc _ = Multiset.card ((B.charpoly.roots.filter fun x => 0 < x)
            + (B.charpoly.roots.filter fun x => x < 0)) := by rw [Multiset.card_add]
    _ ≤ Multiset.card B.charpoly.roots := Multiset.card_le_card hdisj
    _ ≤ _ := h

/-- The quadratic form of a symmetric matrix in an orthonormal basis of eigenvectors. -/
theorem IsHermitian.dotProduct_mulVec_eq_sum {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (v : EuclideanSpace ℝ n) :
    v.ofLp ⬝ᵥ B *ᵥ v.ofLp = ∑ i, hB.eigenvalues i * ⟪hB.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
  have hsymm : (Matrix.toEuclideanLin B).IsSymmetric := isSymmetric_toEuclideanLin_iff.2 hB
  have h1 : v.ofLp ⬝ᵥ B *ᵥ v.ofLp = ⟪v, Matrix.toEuclideanLin B v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    simp [dotProduct_comm]
  rw [h1, ← OrthonormalBasis.sum_inner_mul_inner hB.eigenvectorBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hsymm]
  have : Matrix.toEuclideanLin B (hB.eigenvectorBasis i)
      = hB.eigenvalues i • hB.eigenvectorBasis i := by
    rw [Matrix.toLpLin_apply, hB.mulVec_eigenvectorBasis i]
    rfl
  rw [this, inner_smul_left, real_inner_comm v]
  simp only [conj_trivial]
  ring

/-- A subspace of Euclidean space on which the quadratic form of a symmetric matrix is positive
definite has dimension at most the positive inertia. -/
private theorem IsHermitian.finrank_le_posInertia_aux {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hW : ∀ v ∈ W, v ≠ 0 → 0 < v.ofLp ⬝ᵥ B *ᵥ v.ofLp) :
    Module.finrank ℝ W ≤ B.posInertia := by
  classical
  rw [posInertia_eq_card_of_isHermitian hB]
  set b := hB.eigenvectorBasis
  let π : EuclideanSpace ℝ n →ₗ[ℝ] ({i // 0 < hB.eigenvalues i} → ℝ) :=
    LinearMap.pi fun i => (innerₛₗ ℝ (b i.1))
  have hker : ∀ v ∈ LinearMap.ker π, v ∈ W → v = 0 := by
    intro v hv hvW
    by_contra hne
    have hpos := hW v hvW hne
    rw [hB.dotProduct_mulVec_eq_sum] at hpos
    have hle : ∑ i, hB.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : 0 < hB.eigenvalues i
      · have : π v ⟨i, hi⟩ = 0 := by rw [LinearMap.mem_ker.1 hv]; rfl
        have h0 : ⟪b i, v⟫_ℝ = 0 := this
        rw [h0]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (sq_nonneg _)
    exact absurd hpos (not_lt.2 hle)
  have hdisj : W ⊓ LinearMap.ker π = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvW, hvk⟩
    exact hker v hvk hvW
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker π)
  rw [hdisj, finrank_bot, add_zero] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  have h3 : Module.finrank ℝ (LinearMap.range π) ≤ Fintype.card {i // 0 < hB.eigenvalues i} := by
    calc Module.finrank ℝ (LinearMap.range π)
        ≤ Module.finrank ℝ ({i // 0 < hB.eigenvalues i} → ℝ) := Submodule.finrank_le _
      _ = _ := by simp
  have h4 : Module.finrank ℝ ↥(W ⊔ LinearMap.ker π) ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
    Submodule.finrank_le _
  omega

/-- There is a subspace of Euclidean space, of dimension the positive inertia, on which the
quadratic form of a symmetric matrix is positive definite. -/
private theorem IsHermitian.exists_finrank_eq_posInertia_aux {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ n), Module.finrank ℝ W = B.posInertia ∧
      ∀ v ∈ W, v ≠ 0 → 0 < v.ofLp ⬝ᵥ B *ᵥ v.ofLp := by
  classical
  rw [posInertia_eq_card_of_isHermitian hB]
  set b := hB.eigenvectorBasis
  refine ⟨Submodule.span ℝ (Set.range fun i : {i // 0 < hB.eigenvalues i} => b i.1), ?_, ?_⟩
  · have hli : LinearIndependent ℝ fun i : {i // 0 < hB.eigenvalues i} => b i.1 := by
      have := b.toBasis.linearIndependent.comp (Subtype.val : {i // 0 < hB.eigenvalues i} → n)
        Subtype.val_injective
      simpa [Function.comp_def] using this
    exact finrank_span_eq_card hli
  · intro v hv hne
    have horth : ∀ j, ¬ 0 < hB.eigenvalues j → ⟪b j, v⟫_ℝ = 0 := by
      intro j hj
      refine Submodule.span_induction (p := fun v _ => ⟪b j, v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        have hij : j ≠ i.1 := fun h => hj (h ▸ i.2)
        simpa using b.orthonormal.2 hij
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    rw [hB.dotProduct_mulVec_eq_sum]
    have hnonneg : ∀ i, 0 ≤ hB.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 := by
      intro i
      by_cases hi : 0 < hB.eigenvalues i
      · exact mul_nonneg hi.le (sq_nonneg _)
      · rw [horth i hi]; simp
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hnonneg i) ?_
    intro h0
    have hz : ∀ i, hB.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnonneg i).1 h0.symm i (Finset.mem_univ i)
    apply hne
    rw [← b.sum_repr' v]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : 0 < hB.eigenvalues i
    · have := hz i
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hi.ne'
      · rw [pow_eq_zero_iff two_ne_zero] at h; rw [h, zero_smul]
    · rw [horth i hi, zero_smul]

/-- A subspace of `ℝⁿ` on which the quadratic form `v ↦ vᵀ B v` of a symmetric matrix is positive
definite has dimension at most the positive inertia of `B`. -/
theorem IsHermitian.finrank_le_posInertia {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (W : Submodule ℝ (n → ℝ)) (hW : ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ B *ᵥ v) :
    Module.finrank ℝ W ≤ B.posInertia := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  have h := hB.finrank_le_posInertia_aux (W.map (e.symm : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ n)) ?_
  · rwa [LinearEquiv.finrank_map_eq] at h
  · rintro _ ⟨v, hv, rfl⟩ hne
    have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
    exact hW v hv hv0

/-- There is a subspace of `ℝⁿ`, of dimension the positive inertia of the symmetric matrix `B`,
on which the quadratic form `v ↦ vᵀ B v` is positive definite. -/
theorem IsHermitian.exists_finrank_eq_posInertia {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ∃ W : Submodule ℝ (n → ℝ), Module.finrank ℝ W = B.posInertia ∧
      ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ B *ᵥ v := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  obtain ⟨W, hdim, hW⟩ := hB.exists_finrank_eq_posInertia_aux
  refine ⟨W.map (e : EuclideanSpace ℝ n →ₗ[ℝ] (n → ℝ)), ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq, hdim]
  · rintro _ ⟨v, hv, rfl⟩ hne
    have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
    exact hW v hv hv0

/-- One half of Sylvester's law of inertia: congruence by an invertible matrix does not lower
the positive inertia of a symmetric matrix. -/
theorem IsHermitian.posInertia_le_congr {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) (hP : IsUnit P.det) (hB' : (Pᵀ * B * P).IsHermitian) :
    (Pᵀ * B * P).posInertia ≤ B.posInertia := by
  obtain ⟨W, hdim, hW⟩ := hB'.exists_finrank_eq_posInertia
  have hinj : Function.Injective (Matrix.mulVecLin P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : P *ᵥ v = 0 := hv
    have := congrArg (fun w => P⁻¹ *ᵥ w) hv'
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hP] using this
  have h := hB.finrank_le_posInertia (W.map (Matrix.mulVecLin P)) ?_
  · rw [← hdim]
    rwa [← (Submodule.equivMapOfInjective (Matrix.mulVecLin P) hinj W).finrank_eq] at h
  · rintro _ ⟨v, hv, rfl⟩ hne
    have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
    have := hW v hv hv0
    simp only [Matrix.mulVecLin_apply]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
    exact this

/-- **Sylvester's law of inertia** for the positive index: for a symmetric real matrix `B` and an
invertible matrix `P`, the matrices `Pᵀ B P` and `B` have the same number of positive
eigenvalues. -/
theorem IsHermitian.posInertia_congr {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) (hP : IsUnit P.det) :
    (Pᵀ * B * P).posInertia = B.posInertia := by
  have hB' : (Pᵀ * B * P).IsHermitian := by
    have h := isHermitian_conjTranspose_mul_mul P hB
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  refine le_antisymm (hB.posInertia_le_congr P hP hB') ?_
  have hP' : IsUnit (P⁻¹).det := Matrix.isUnit_nonsing_inv_det P hP
  have hback : (P⁻¹)ᵀ * (Pᵀ * B * P) * P⁻¹ = B := by
    rw [transpose_nonsing_inv]
    have h1 : (Pᵀ)⁻¹ * Pᵀ = 1 := Matrix.nonsing_inv_mul _ (by rwa [det_transpose])
    have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
    calc (Pᵀ)⁻¹ * (Pᵀ * B * P) * P⁻¹ = ((Pᵀ)⁻¹ * Pᵀ) * B * (P * P⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = B := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have h := hB'.posInertia_le_congr P⁻¹ hP' (by rw [hback]; exact hB)
  rwa [hback] at h

/-- **Sylvester's law of inertia** for the negative index. -/
theorem IsHermitian.negInertia_congr {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) (hP : IsUnit P.det) :
    (Pᵀ * B * P).negInertia = B.negInertia := by
  rw [negInertia_eq_posInertia_neg, negInertia_eq_posInertia_neg B]
  have hneg : (-B).IsHermitian := hB.neg
  have := hneg.posInertia_congr P hP
  rwa [Matrix.mul_neg, Matrix.neg_mul] at this

/-- **Sylvester's law of inertia** for the signature. -/
theorem IsHermitian.signature_congr {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) (hP : IsUnit P.det) :
    (Pᵀ * B * P).signature = B.signature := by
  unfold signature
  rw [hB.posInertia_congr P hP, hB.negInertia_congr P hP]

/-- The positive and the negative inertia of a real symmetric matrix with nonzero determinant
add up to the size of the matrix: no eigenvalue is zero. -/
theorem posInertia_add_negInertia_eq_card_of_det_ne_zero {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (hdet : B.det ≠ 0) : B.posInertia + B.negInertia = Fintype.card n := by
  have hne : ∀ i, hB.eigenvalues i ≠ 0 := fun i h0 => hdet (by
    rw [hB.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  rw [posInertia_eq_card_of_isHermitian hB, negInertia_eq_card_of_isHermitian hB,
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint, ← Finset.card_univ]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (lt_or_gt_of_ne (hne i)).symm
  · exact Finset.disjoint_filter.2 fun i _ h1 h2 => lt_asymm h1 h2

/-- The positive and the negative inertia of a symmetric integer matrix with nonzero determinant,
read over the reals, add up to the size of the matrix. -/
theorem posInertia_add_negInertia_map_intCast_of_det_ne_zero {A : Matrix n n ℤ} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) :
    (A.map (Int.cast : ℤ → ℝ)).posInertia + (A.map (Int.cast : ℤ → ℝ)).negInertia =
      Fintype.card n := by
  have hB : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hA.eq]
  refine posInertia_add_negInertia_eq_card_of_det_ne_zero hB ?_
  have h := (Int.castRingHom ℝ).map_det A
  rw [show (Int.castRingHom ℝ).mapMatrix A = A.map (Int.cast : ℤ → ℝ) from rfl] at h
  rw [← h, eq_intCast]
  exact_mod_cast hdet

end Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Renaming the rows and columns of a real square matrix by a bijection does not change the
number of its positive eigenvalues. -/
theorem posInertia_submatrix_equiv (e : m ≃ n) (B : Matrix n n ℝ) :
    (B.submatrix e e).posInertia = B.posInertia := by
  unfold posInertia
  rw [show B.submatrix e e = reindex e.symm e.symm B from rfl, charpoly_reindex]

/-- Renaming the rows and columns of a real square matrix by a bijection does not change the
number of its negative eigenvalues. -/
theorem negInertia_submatrix_equiv (e : m ≃ n) (B : Matrix n n ℝ) :
    (B.submatrix e e).negInertia = B.negInertia := by
  unfold negInertia
  rw [show B.submatrix e e = reindex e.symm e.symm B from rfl, charpoly_reindex]

/-- Two integer matrices that agree under a bijection of their index sets have the same number of
positive eigenvalues. -/
theorem posInertia_map_intCast_eq_of_equiv (e : m ≃ n) (B : Matrix m m ℤ) (C : Matrix n n ℤ)
    (h : ∀ a b, B a b = C (e a) (e b)) :
    (B.map (Int.cast : ℤ → ℝ)).posInertia = (C.map (Int.cast : ℤ → ℝ)).posInertia := by
  have hB : B.map (Int.cast : ℤ → ℝ) = (C.map (Int.cast : ℤ → ℝ)).submatrix e e := by
    ext a b
    simp [h a b]
  rw [hB, posInertia_submatrix_equiv]

/-- Two integer matrices that agree under a bijection of their index sets have the same number of
negative eigenvalues. -/
theorem negInertia_map_intCast_eq_of_equiv (e : m ≃ n) (B : Matrix m m ℤ) (C : Matrix n n ℤ)
    (h : ∀ a b, B a b = C (e a) (e b)) :
    (B.map (Int.cast : ℤ → ℝ)).negInertia = (C.map (Int.cast : ℤ → ℝ)).negInertia := by
  have hB : B.map (Int.cast : ℤ → ℝ) = (C.map (Int.cast : ℤ → ℝ)).submatrix e e := by
    ext a b
    simp [h a b]
  rw [hB, negInertia_submatrix_equiv]

/-- The characteristic polynomial of a real block diagonal matrix has the roots of those of the
two blocks. -/
theorem roots_charpoly_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 0 D).charpoly.roots = A.charpoly.roots + D.charpoly.roots := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂]
  exact Polynomial.roots_mul
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)

/-- The number of positive eigenvalues of a real block diagonal matrix is the sum of those of its
blocks. -/
theorem posInertia_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 0 D).posInertia = A.posInertia + D.posInertia := by
  unfold Matrix.posInertia
  rw [roots_charpoly_fromBlocks_zero, Multiset.filter_add, Multiset.card_add]

/-- The number of negative eigenvalues of a real block diagonal matrix is the sum of those of its
blocks. -/
theorem negInertia_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 0 D).negInertia = A.negInertia + D.negInertia := by
  unfold Matrix.negInertia
  rw [roots_charpoly_fromBlocks_zero, Multiset.filter_add, Multiset.card_add]

end Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A symmetric integer matrix is a symmetric real matrix. -/
theorem IsSymm.isHermitian_map_intCast {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, map_apply, star_trivial]
  rw [hA.apply]

omit [DecidableEq ι] in
/-- The real matrix of a congruence of integer matrices. -/
theorem map_intCast_mul_mul_transpose (A M : Matrix ι ι ℤ) :
    (M * A * Mᵀ).map (Int.cast : ℤ → ℝ) =
      ((M.map (Int.cast : ℤ → ℝ))ᵀ)ᵀ * A.map (Int.cast : ℤ → ℝ) *
        (M.map (Int.cast : ℤ → ℝ))ᵀ := by
  rw [transpose_transpose]
  have h := Matrix.map_mul (L := M * A) (M := Mᵀ) (f := Int.castRingHom ℝ)
  have h' := Matrix.map_mul (L := M) (M := A) (f := Int.castRingHom ℝ)
  rw [h'] at h
  exact h

/-- The determinant of the real matrix of an integer matrix with determinant not zero is a
unit. -/
theorem isUnit_det_transpose_map_intCast {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    IsUnit ((M.map (Int.cast : ℤ → ℝ))ᵀ).det := by
  rw [det_transpose]
  have h := (Int.castRingHom ℝ).map_det M
  have h' : (M.map (Int.cast : ℤ → ℝ)).det = ((M.det : ℤ) : ℝ) := h.symm
  rw [h']
  exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hM)

/-- **Sylvester's law of inertia for integer matrices**, positive index: a symmetric integer
matrix `A` and the matrix `M A Mᵀ`, for an integer matrix `M` with determinant not zero, have
the same number of positive eigenvalues. -/
theorem posInertia_map_intCast_mul_mul_transpose {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    ((M * A * Mᵀ).map (Int.cast : ℤ → ℝ)).posInertia =
      (A.map (Int.cast : ℤ → ℝ)).posInertia := by
  rw [map_intCast_mul_mul_transpose]
  exact hA.isHermitian_map_intCast.posInertia_congr _ (isUnit_det_transpose_map_intCast hM)

/-- **Sylvester's law of inertia for integer matrices**, negative index. -/
theorem negInertia_map_intCast_mul_mul_transpose {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    ((M * A * Mᵀ).map (Int.cast : ℤ → ℝ)).negInertia =
      (A.map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [map_intCast_mul_mul_transpose]
  exact hA.isHermitian_map_intCast.negInertia_congr _ (isUnit_det_transpose_map_intCast hM)

end Matrix
