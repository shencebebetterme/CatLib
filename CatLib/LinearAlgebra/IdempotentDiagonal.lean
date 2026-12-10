module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Diagonal algebras from complete orthogonal idempotents

The spectral expansion f ↦ ∑_i f(i)e_i respects pointwise multiplication.
Taking tensor products gives spectral idempotents indexed by ordered pairs.
-/

@[expose] public section
noncomputable section
namespace CompleteOrthogonalIdempotents
open TensorProduct
open scoped BigOperators Classical
variable {k I J A B : Type*} [CommSemiring k] [Fintype I] [Fintype J]
  [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]
  {p : I → A} {q : J → B}

/-- The spectral expansion in an orthogonal partition of 1 defines an algebra
map from the finite function algebra kᴵ. -/
def diagonal (h : CompleteOrthogonalIdempotents p) : (I → k) →ₐ[k] A where
  toFun f := ∑ i, f i • p i
  map_one' := by simpa using h.complete
  map_zero' := by simp
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.mul_sum, h.mul_eq, smul_ite, mul_smul]
    exact smul_comm _ _ _
  commutes' r := by
    change ∑ i, r • p i = _
    rw [← Finset.smul_sum, h.complete, Algebra.smul_def, mul_one]

/-- Evaluation of the diagonal algebra map is the finite sum ∑_i f(i)e_i. -/
theorem diagonal_apply (h : CompleteOrthogonalIdempotents p) (f : I → k) :
    h.diagonal f = ∑ i, f i • p i := rfl

/-- The tensor projections e_i ⊗ f_j give a complete orthogonal family in A ⊗ B. -/
theorem tensor (h : CompleteOrthogonalIdempotents p) (l : CompleteOrthogonalIdempotents q) :
    CompleteOrthogonalIdempotents (fun v : I × J => p v.1 ⊗ₜ[k] q v.2) := by
  refine ⟨OrthogonalIdempotents.iff_mul_eq.mpr ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨r,s⟩
    by_cases hi : i = r <;> by_cases hj : j = s <;>
      simp [Algebra.TensorProduct.tmul_mul_tmul, h.mul_eq, l.mul_eq, hi, hj]
  · rw [Fintype.sum_prod_type]
    simp only [← TensorProduct.tmul_sum, l.complete, ← TensorProduct.sum_tmul, h.complete,
      Algebra.TensorProduct.one_def]

/-- If e_i v = δ_{i,j} v, the diagonal f acts on the left by f(j). -/
theorem diagonal_mul (h : CompleteOrthogonalIdempotents p) (f : I → k) (v : A) (j : I)
    (hv : ∀ i, p i * v = if i = j then v else 0) :
    h.diagonal f * v = f j • v := by
  simp [diagonal_apply, Finset.sum_mul, hv, smul_ite]

/-- If v e_i = δ_{i,j} v, the diagonal f acts on the right by f(j). -/
theorem mul_diagonal (h : CompleteOrthogonalIdempotents p) (v : A) (j : I) (f : I → k)
    (hv : ∀ i, v * p i = if i = j then v else 0) :
    v * h.diagonal f = f j • v := by
  simp [diagonal_apply, Finset.mul_sum, hv, smul_ite]

end CompleteOrthogonalIdempotents
