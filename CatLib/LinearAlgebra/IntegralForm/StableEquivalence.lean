/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Discriminant
import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Abel

/-! # Stable equivalence from the discriminant pairing

Lift an isometry to an integral matrix. An explicit block change of basis
splits off the other form, with unimodular complements on both sides.
-/

@[expose] public section
namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- If `P A = A' Q` and `Qᵀ P + A S = 1`, the block sum of `A` and `[[A', P], [Pᵀ, -S]]` is
congruent to the block sum of `A'` and `[[A + Qᵀ A' Q, Qᵀ P], [Pᵀ Q, -S]]`. -/
theorem congruent_fromBlocks_of_mul_eq {R : Type*} [CommRing R] {A : Matrix m m R}
    {A' : Matrix n n R} {S : Matrix m m R} {P Q : Matrix n m R} (hA : A.IsSymm) (hA' : A'.IsSymm)
    (hS : S.IsSymm) (hPA : P * A = A' * Q) (hQS : Qᵀ * P + A * S = 1) :
    Congruent (fromBlocks A 0 0 (fromBlocks A' P Pᵀ (-S)))
      (fromBlocks A' 0 0 (fromBlocks (A + Qᵀ * A' * Q) (Qᵀ * P) (Pᵀ * Q) (-S))) := by
  have hAP : A * Pᵀ = Qᵀ * A' := by
    rw [← hA.eq, ← transpose_mul, hPA, transpose_mul, hA'.eq]
  have hSA : S * A = 1 - Pᵀ * Q := by
    rw [eq_sub_iff_add_eq', ← transpose_one, ← hQS]
    simp [transpose_mul, hA.eq, hS.eq]
  have hPQA : P * Qᵀ * A' = P * A * Pᵀ := by rw [Matrix.mul_assoc, ← hAP, Matrix.mul_assoc]
  have h1 : A' * (1 - Q * Pᵀ) + P * (A * Pᵀ) = A' := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc A', ← hPA, Matrix.mul_assoc,
      sub_add_cancel]
  have h2 : Pᵀ * (1 - Q * Pᵀ) + -S * (A * Pᵀ) = 0 := by
    rw [Matrix.neg_mul, ← Matrix.mul_assoc S, hSA, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_neg_eq_zero]
  -- the columns of the new basis: the image of `A'`, then its orthogonal complement
  let T : Matrix (m ⊕ (n ⊕ m)) (n ⊕ (m ⊕ m)) R :=
    fromBlocks (-Pᵀ) (fromCols 1 0) (fromRows (1 - Q * Pᵀ) (A * Pᵀ)) (fromBlocks Q 0 0 1)
  let T' : Matrix (n ⊕ (m ⊕ m)) (m ⊕ (n ⊕ m)) R :=
    fromBlocks (-Q) (fromCols 1 0) (fromRows (1 - Pᵀ * Q) (A * Pᵀ * Q))
      (fromBlocks Pᵀ 0 (-(A * Pᵀ)) 1)
  have hl : T * T' = 1 := by
    simp only [T, T', fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows,
      fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add]
    ext (i | i | i) (j | j | j) <;>
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_apply, fromBlocks]
  have hr : T' * T = 1 := by
    simp only [T, T', fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows,
      fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add]
    ext (i | i | i) (j | j | j) <;>
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_apply, fromBlocks]
  refine ⟨T, T', hl, hr, ?_⟩
  have hBT : fromBlocks A 0 0 (fromBlocks A' P Pᵀ (-S)) * T =
      fromBlocks (-(A * Pᵀ)) (fromCols A 0) (fromRows A' 0)
        (fromBlocks (A' * Q) P (Pᵀ * Q) (-S)) := by
    simp only [T, fromBlocks_multiply, mul_fromCols, fromBlocks_mul_fromRows, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add, neg_zero, h1, h2]
  rw [Matrix.mul_assoc, hBT]
  simp only [T, fromBlocks_transpose, transpose_fromCols, transpose_fromRows, transpose_neg,
    transpose_transpose, transpose_one, transpose_zero, transpose_sub, transpose_mul, hA.eq,
    fromBlocks_multiply, fromCols_mul_fromRows, fromRows_mul, mul_fromCols, fromCols_mul_fromBlocks,
    fromBlocks_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.sub_mul]
  congr 1
  · rw [hPQA, Matrix.mul_assoc P A]
    abel
  · have e1 : P * Qᵀ * (A' * Q) = P * A * (Pᵀ * Q) := by
      rw [← Matrix.mul_assoc, hPQA]
      simp only [Matrix.mul_assoc]
    have e2 : P * Qᵀ * P + P * A * S = P := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hQS, Matrix.mul_one]
    rw [e1, sub_add_cancel, show P - P * Qᵀ * P + -(P * A * S) = 0 by
      rw [← sub_eq_add_neg, sub_sub, e2, sub_self], hPA]
    ext i (j | j) <;> simp
  · rw [hAP]
    exact neg_add_cancel _
  · ext (i | i) (j | j) <;> simp [Matrix.mul_assoc, fromBlocks]

omit [DecidableEq m] in
/-- The rational matrix of a product of integer matrices. -/
theorem map_mul_intCast_rat {l p : Type*} (M : Matrix l m ℤ) (N : Matrix m p ℤ) :
    (M * N).map (Int.cast : ℤ → ℚ) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

/-- **Stable equivalence.**  Let `A` and `A'` be nonsingular symmetric integer matrices with
determinants of the same absolute value, and let the integer matrix `P` induce an isometry of
their discriminant pairings: it carries the image of `A` into that of `A'`, and `A⁻¹ - Pᵀ A'⁻¹ P`
is integral.  Then `A` and `A'` become congruent after adding unimodular blocks. -/
theorem exists_unimodular_congruent_of_dualPairing {A : Matrix m m ℤ} {A' : Matrix n n ℤ}
    {P : Matrix n m ℤ} (hA : A.IsSymm) (hA' : A'.IsSymm) (hA0 : A.det ≠ 0) (hA'0 : A'.det ≠ 0)
    (hdet : A.det.natAbs = A'.det.natAbs)
    (hP : ∀ j, ∃ q, A' *ᵥ q = P *ᵥ fun i => A i j)
    (hform : ∀ i j, ∃ s : ℤ, dualPairing A (Pi.single i 1) (Pi.single j 1) -
      dualPairing A' (fun k => P k i) (fun k => P k j) = s) :
    ∃ (U : Matrix (n ⊕ m) (n ⊕ m) ℤ) (W : Matrix (m ⊕ m) (m ⊕ m) ℤ),
      U.IsSymm ∧ W.IsSymm ∧ IsUnit U.det ∧ IsUnit W.det ∧
        Congruent (fromBlocks A 0 0 U) (fromBlocks A' 0 0 W) := by
  choose q hq using hP
  choose s hs using hform
  set Q : Matrix n m ℤ := of fun k j => q j k
  set S : Matrix m m ℤ := of s
  have hPA : P * A = A' * Q := by
    ext k j
    exact (congrFun (hq j) k).symm
  have hS : S.IsSymm := IsSymm.ext fun i j => Int.cast_injective (α := ℚ) <| by
    show ((s j i : ℤ) : ℚ) = s i j
    rw [← hs, ← hs, dualPairing_comm hA, dualPairing_comm hA']
  have hSq : S.map (Int.cast : ℤ → ℚ) = (A.map (Int.cast : ℤ → ℚ))⁻¹ -
      (P.map (Int.cast : ℤ → ℚ))ᵀ * (A'.map (Int.cast : ℤ → ℚ))⁻¹ * P.map Int.cast := by
    ext i j
    show ((s i j : ℤ) : ℚ) = _
    rw [← hs, Matrix.sub_apply, Matrix.mul_assoc]
    simp only [dualPairing, ratCastVec, mul_apply, dotProduct, mulVec, transpose_apply, map_apply,
      Finset.mul_sum, Pi.single_apply]
    simp
  have hQS : Qᵀ * P + A * S = 1 := by
    refine map_injective (Int.cast_injective (α := ℚ)) ?_
    have hu := isUnit_det_map_intCast_rat hA0
    have hu' := isUnit_det_map_intCast_rat hA'0
    have hQ : (Qᵀ).map (Int.cast : ℤ → ℚ) = A.map Int.cast * (P.map Int.cast)ᵀ *
        (A'.map (Int.cast : ℤ → ℚ))⁻¹ := by
      have h := congrArg (fun M => (Matrix.map M (Int.cast : ℤ → ℚ))ᵀ) hPA
      rw [map_mul_intCast_rat, map_mul_intCast_rat, transpose_mul, transpose_mul,
        (hA.map (Int.cast : ℤ → ℚ)).eq,
        (hA'.map (Int.cast : ℤ → ℚ)).eq] at h
      rw [h, mul_nonsing_inv_cancel_right _ _ hu', transpose_map]
    show (Qᵀ * P + A * S).map (Int.cast : ℤ → ℚ) = (1 : Matrix m m ℤ).map (Int.cast : ℤ → ℚ)
    rw [Matrix.map_add _ Int.cast_add, map_mul_intCast_rat, map_mul_intCast_rat, hQ, hSq,
      Matrix.mul_sub, mul_nonsing_inv _ hu,
      Matrix.map_one _ Int.cast_zero Int.cast_one]
    simp only [Matrix.mul_assoc]
    abel
  have hU : IsUnit (fromBlocks A' P Pᵀ (-S)).det := by
    have h : fromBlocks A' P Pᵀ (-S) * fromBlocks 1 Q 0 (-A) = fromBlocks A' 0 Pᵀ 1 := by
      rw [fromBlocks_multiply]
      congr 1
      · simp
      · rw [Matrix.mul_neg, hPA, add_neg_cancel]
      · simp
      · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← transpose_one, ← hQS]
        simp [transpose_mul, hA.eq, hS.eq]
    have h := congrArg (fun M => Int.natAbs (det M)) h
    simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul, mul_one,
      det_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow] at h
    rw [Int.isUnit_iff_natAbs_eq]
    exact Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.2 hA0) (by rw [one_mul, h, hdet])
  have hc := congruent_fromBlocks_of_mul_eq hA hA' hS hPA hQS
  refine ⟨_, _, IsSymm.fromBlocks hA' rfl hS.neg, IsSymm.fromBlocks ?_ ?_ hS.neg, hU, ?_, hc⟩
  · exact hA.add (by
      show (Qᵀ * A' * Q)ᵀ = _
      rw [transpose_mul, transpose_mul, transpose_transpose, hA'.eq, Matrix.mul_assoc])
  · rw [transpose_mul, transpose_transpose]
  · have h := Congruent.natAbs_det_eq hc
    rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, Int.natAbs_mul, Int.natAbs_mul,
      Int.isUnit_iff_natAbs_eq.1 hU, mul_one, hdet] at h
    rw [Int.isUnit_iff_natAbs_eq]
    exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.2 hA'0) (by rw [h, mul_one])

/-- An isometry of the discriminant groups suffices for stable congruence.
Projectivity gives an integral lift of the isometry on representatives. -/
theorem exists_unimodular_congruent_of_isometry {A : Matrix m m ℤ} {B : Matrix n n ℤ}
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (F : integralCokernel A ≃+ integralCokernel B)
    (h : ∀ x y x' y', F (Submodule.Quotient.mk x) = Submodule.Quotient.mk x' →
      F (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' →
      ∃ z : ℤ, dualPairing A x y - dualPairing B x' y' = z) :
    ∃ (U : Matrix (n ⊕ m) (n ⊕ m) ℤ) (W : Matrix (m ⊕ m) (m ⊕ m) ℤ),
      U.IsSymm ∧ W.IsSymm ∧ IsUnit U.det ∧ IsUnit W.det ∧
        Congruent (fromBlocks A 0 0 U) (fromBlocks B 0 0 W) := by
  let f := F.toIntLinearEquiv.toLinearMap ∘ₗ (LinearMap.range A.mulVecLin).mkQ
  obtain ⟨p, hp⟩ := Module.projective_lifting_property (LinearMap.range B.mulVecLin).mkQ f
    (Submodule.mkQ_surjective _)
  let P := LinearMap.toMatrix' p
  have he (x : m → ℤ) : F (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (P *ᵥ x) : integralCokernel B) := by
    rw [show P *ᵥ x = p x from LinearMap.toMatrix'_mulVec p x]
    exact DFunLike.congr_fun hp.symm x
  apply exists_unimodular_congruent_of_dualPairing (P := P) hA hB ha hb
  · rw [← natCard_integralCokernel ha, ← natCard_integralCokernel hb]
    exact Nat.card_congr F.toEquiv
  · intro j
    rw [← mem_range_mulVecLin, ← Submodule.Quotient.mk_eq_zero, ← he, map_eq_zero_iff F F.injective,
      Submodule.Quotient.mk_eq_zero, mem_range_mulVecLin]
    exact ⟨Pi.single j 1, mulVec_single_one A j⟩
  · intro i j
    apply h
    · exact (he _).trans (congrArg Submodule.Quotient.mk
        (show P *ᵥ Pi.single i 1 = fun k => P k i from mulVec_single_one P i))
    · exact (he _).trans (congrArg Submodule.Quotient.mk
        (show P *ᵥ Pi.single j 1 = fun k => P k j from mulVec_single_one P j))

end Matrix
