module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Basic.Real.Basic

/-!
# The signature of a possibly singular linking form

The integer `σ(Q) = sigPos Q − sigNeg Q` is invariant under isometry
and additive under orthogonal sums. Specializing to `x ↦ xᵀ A x` gives the
signature of an integral linking matrix. All signatures ignore the radical.
See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§4.1, for the signature convention in the surgery formula.
-/

@[expose] public section
noncomputable section

open QuadraticMap QuadraticForm Matrix
namespace CatLib

section Forms

variable {k V W : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The signed difference of the two indices of inertia, `σ = n₊ − n₋`. -/
def formSignature (Q : QuadraticForm k V) : ℤ := (sigPos Q : ℤ) - sigNeg Q

omit [IsStrictOrderedRing k] in
/-- Sylvester's law of inertia for `σ(Q)`, allowing singular forms. -/
theorem formSignature_eq_of_equivalent {Q : QuadraticForm k V} {R : QuadraticForm k W}
    (e : Q.Equivalent R) : formSignature Q = formSignature R := by
  rw [formSignature, formSignature, e.sigPos_eq, e.sigNeg_eq]

omit [IsStrictOrderedRing k] in
/-- Negating the form swaps the two indices, so `σ(−Q) = −σ(Q)`. -/
@[simp] theorem formSignature_neg (Q : QuadraticForm k V) :
    formSignature (-Q) = -formSignature Q := by
  simp [formSignature]

/-- Each positive weight contributes `1`, each negative weight `−1`, and a
zero weight contributes `0` to the signature of a diagonal form. -/
theorem formSignature_weightedSumSquares {ι : Type*} [Fintype ι] (w : ι → k) :
    formSignature (weightedSumSquares k w) =
      ∑ i, ((if 0 < w i then (1 : ℤ) else 0) - (if w i < 0 then 1 else 0)) := by
  classical
  rw [formSignature, sigPos_weightedSumSquares, sigNeg_weightedSumSquares,
    Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  simp [Set.ncard_eq_toFinset_card']

omit [LinearOrder k] [IsStrictOrderedRing k] in
private theorem weightedSumSquares_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → k) (v : κ → k) :
    (weightedSumSquares k (Sum.elim w v)).Equivalent
      ((weightedSumSquares k w).prod (weightedSumSquares k v)) := by
  refine ⟨LinearEquiv.sumArrowLequivProdArrow ι κ k k, ?_⟩
  intro x
  simp [QuadraticMap.prod_apply, weightedSumSquares_apply, Fintype.sum_sum_type]

/-- Additivity `σ(Q ⊥ R) = σ(Q) + σ(R)` over an ordered field. -/
theorem formSignature_prod [FiniteDimensional k V] [FiniteDimensional k W]
    (Q : QuadraticForm k V) (R : QuadraticForm k W) :
    formSignature (Q.prod R) = formSignature Q + formSignature R := by
  let : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w, hw⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨v, hv⟩ := R.equivalent_weightedSumSquares
  rw [formSignature_eq_of_equivalent (hw.prod hv), formSignature_eq_of_equivalent hw,
    formSignature_eq_of_equivalent hv, ← formSignature_eq_of_equivalent (weightedSumSquares_prod w v),
    formSignature_weightedSumSquares, formSignature_weightedSumSquares,
    formSignature_weightedSumSquares, Fintype.sum_sum_type]
  rfl

end Forms

namespace LinkingMatrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The real quadratic form `x ↦ xᵀ A x` of an integral matrix. -/
def form (A : Matrix ι ι ℤ) : QuadraticForm ℝ (ι → ℝ) :=
  ((Int.castRingHom ℝ).mapMatrix A).toQuadraticForm'

theorem form_apply (A : Matrix ι ι ℤ) (x : ι → ℝ) :
    form A x = x ⬝ᵥ ((Int.castRingHom ℝ).mapMatrix A) *ᵥ x := by
  simp [form, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- The real signature of the integral linking form `xᵀ A x`. -/
def signature (A : Matrix ι ι ℤ) : ℤ := formSignature (form A)

/-- Negating every coefficient of the linking form changes the sign of `σ`. -/
@[simp] theorem signature_neg (A : Matrix ι ι ℤ) : signature (-A) = -signature A := by
  have h : form (-A) = -form A := by
    ext1 x
    change form (-A) x = -(form A x)
    rw [form_apply, form_apply, map_neg, neg_mulVec, dotProduct_neg]
  rw [signature, h, formSignature_neg]
  rfl

/-- Changing the basis by any unimodular matrix `P` leaves the signature
of `Pᵀ A P` unchanged. -/
theorem signature_congr (A P : Matrix ι ι ℤ) (hP : IsUnit P) :
    signature (Pᵀ * A * P) = signature A := by
  let F : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
  obtain ⟨U, hU⟩ := hP.map F
  apply formSignature_eq_of_equivalent
  refine ⟨Matrix.toLin'OfInv U.inv_val U.val_inv, ?_⟩
  intro x
  change form A ((U : Matrix ι ι ℝ) *ᵥ x) = form (Pᵀ * A * P) x
  rw [hU, form_apply, form_apply, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x, show (Int.castRingHom ℝ).mapMatrix Pᵀ = (F P)ᵀ by rfl, vecMul_transpose]

/-- Relabeling the components by `e : ι ≃ κ` preserves the signature. -/
theorem signature_reindex (A : Matrix ι ι ℤ) (e : ι ≃ κ) :
    signature (reindex e e A) = signature A := by
  apply formSignature_eq_of_equivalent
  refine ⟨LinearEquiv.funCongrLeft ℝ ℝ e, ?_⟩
  intro x
  rw [form_apply, form_apply]
  change (x ∘ e) ⬝ᵥ ((Int.castRingHom ℝ).mapMatrix A) *ᵥ (x ∘ e) = _
  simp only [mulVec, dotProduct, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun i => congrArg (x (e i) * ·) ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp

/-- For a diagonal matrix, `σ(diag w) = ∑ᵢ sign(wᵢ)`. -/
theorem signature_diagonal (w : ι → ℤ) :
    signature (diagonal w) =
      ∑ i, ((if 0 < w i then (1 : ℤ) else 0) - (if w i < 0 then 1 else 0)) := by
  have diag : (Int.castRingHom ℝ).mapMatrix (diagonal w) =
      diagonal (fun i => (w i : ℝ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hw : form (diagonal w) = weightedSumSquares ℝ (fun i => (w i : ℝ)) := by
    ext1 x
    rw [form_apply, diag, weightedSumSquares_apply]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, smul_eq_mul]
    ring
  rw [signature, hw, formSignature_weightedSumSquares]
  simp

@[simp] theorem signature_empty [IsEmpty ι] (A : Matrix ι ι ℤ) : signature A = 0 := by
  rw [show A = diagonal (fun _ => 0) by ext i; exact isEmptyElim i, signature_diagonal]
  simp

/-- Disjoint blocks have additive signature, `σ(A ⊕ B) = σ(A) + σ(B)`. -/
theorem signature_fromBlocks (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    signature (fromBlocks A 0 0 B) = signature A + signature B := by
  unfold signature
  rw [← formSignature_prod]
  apply formSignature_eq_of_equivalent
  refine ⟨LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ, ?_⟩
  intro x
  rw [QuadraticMap.prod_apply, form_apply, form_apply, form_apply]
  have block : (Int.castRingHom ℝ).mapMatrix (fromBlocks A 0 0 B) =
      fromBlocks ((Int.castRingHom ℝ).mapMatrix A) 0 0 ((Int.castRingHom ℝ).mapMatrix B) := by
    ext i j
    cases i <;> cases j <;> simp
  rw [block, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]
  rfl

end LinkingMatrix
end CatLib
