/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Lemmas on the adjoint action of a Hopf algebra on itself.
-/
public import Canon.Hopf.Adjoint
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

@[expose] public section
/-! # The adjoint action: first properties -/

open HopfAlgebra
open scoped Coalgebra TensorProduct

namespace Hopf

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

variable (R) in
/-- The linear map `a ⊗ b ↦ a * y * S b`, whose value at the coproduct of `x` is `x ▷ y`. -/
noncomputable def adjointAux (y : A) : A ⊗[R] A →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y) (antipode R)

/-- The auxiliary map on pure tensors. -/
@[simp]
theorem adjointAux_tmul (y a b : A) : adjointAux R y (a ⊗ₜ[R] b) = a * y * antipode R b := by
  simp [adjointAux]

/-- The adjoint action is the auxiliary map evaluated at the coproduct. -/
theorem adjoint_apply (x y : A) :
    adjoint R x y = adjointAux R y (Coalgebra.comul x) := rfl

/-- The adjoint action as a sum over a representation `∑ x₁ ⊗ x₂` of the coproduct of `x`:
`x ▷ y = ∑ x₁ * y * S x₂`. -/
theorem adjoint_eq_sum (x y : A) :
    adjoint R x y = ∑ i ∈ (ℛ R x).index, (ℛ R x).left i * y * antipode R ((ℛ R x).right i) := by
  rw [adjoint_apply]
  conv_lhs => rw [← (ℛ R x).eq]
  simp [map_sum]

/-- The auxiliary map turns products of tensors into iterated actions. -/
theorem adjointAux_mul (y : A) (s t : A ⊗[R] A) :
    adjointAux R y (s * t) = adjointAux R (adjointAux R y t) s := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' => simp [add_mul, hs, hs']
  | tmul a b =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' =>
      rw [mul_add, map_add, ht, ht', map_add]
      simp [mul_add, add_mul]
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

/-- The adjoint action is multiplicative in the acting element: `(x * x') ▷ y = x ▷ (x' ▷ y)`. -/
theorem adjoint_mul_left (x x' y : A) : adjoint R (x * x') y = adjoint R x (adjoint R x' y) := by
  rw [adjoint_apply, Bialgebra.comul_mul, adjointAux_mul, ← adjoint_apply, ← adjoint_apply]

/-- The unit acts trivially: `1 ▷ y = y`. -/
theorem adjoint_one_left (y : A) : adjoint R (1 : A) y = y := by
  rw [adjoint_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def, adjointAux_tmul]
  simp

/-- Acting on the unit gives the counit: `x ▷ 1 = ε x`. -/
theorem adjoint_one_right (x : A) :
    adjoint R x (1 : A) = algebraMap R A (Coalgebra.counit x) := by
  rw [adjoint_apply, ← mul_antipode_lTensor_comul_apply]
  have h : adjointAux R (1 : A) = LinearMap.mul' R A ∘ₗ (antipode R).lTensor A := by
    ext a b
    simp
  rw [h, LinearMap.comp_apply]

/-- Multiplication is recovered from the adjoint action: `∑ (x₁ ▷ y) * x₂ = x * y`. -/
theorem mul_map_adjoint_comul (x y : A) :
    LinearMap.mul' R A (TensorProduct.map ((adjoint R).flip y) LinearMap.id (Coalgebra.comul x)) =
      x * y := by
  have h1 : LinearMap.mul' R A ∘ₗ TensorProduct.map ((adjoint R).flip y) LinearMap.id =
      (LinearMap.mul' R A ∘ₗ TensorProduct.map (adjointAux R y) LinearMap.id) ∘ₗ
        (Coalgebra.comul (R := R) (A := A)).rTensor A := by
    ext a c
    simp [adjoint_apply]
  have h2 : (LinearMap.mul' R A ∘ₗ TensorProduct.map (adjointAux R y) LinearMap.id) ∘ₗ
      (TensorProduct.assoc R A A A).symm.toLinearMap =
      LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A) := by
    ext a b c
    simp [mul_assoc]
  have h3 : LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A) ∘ₗ
        (Coalgebra.comul (R := R) (A := A)).lTensor A =
      LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (Algebra.linearMap R A ∘ₗ Coalgebra.counit) := by
    rw [← mul_antipode_rTensor_comul]
    ext a b
    simp
  have h4 : LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (Algebra.linearMap R A ∘ₗ Coalgebra.counit) =
      (LinearMap.mulRight R y ∘ₗ (TensorProduct.rid R A).toLinearMap) ∘ₗ
        (Coalgebra.counit (R := R) (A := A)).lTensor A := by
    ext a b
    simp [Algebra.smul_def, mul_assoc, Algebra.commutes]
  calc LinearMap.mul' R A (TensorProduct.map ((adjoint R).flip y) LinearMap.id (Coalgebra.comul x))
      = (LinearMap.mul' R A ∘ₗ TensorProduct.map (adjointAux R y) LinearMap.id)
          ((Coalgebra.comul (R := R) (A := A)).rTensor A (Coalgebra.comul x)) := by
        rw [← LinearMap.comp_apply, h1, LinearMap.comp_apply]
    _ = (LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
          (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A))
          ((Coalgebra.comul (R := R) (A := A)).lTensor A (Coalgebra.comul x)) := by
        rw [← Coalgebra.coassoc_symm_apply, ← h2]; rfl
    _ = (LinearMap.mulRight R y ∘ₗ (TensorProduct.rid R A).toLinearMap)
          ((Coalgebra.counit (R := R) (A := A)).lTensor A (Coalgebra.comul x)) :=
        LinearMap.congr_fun (h3.trans h4) (Coalgebra.comul x)
    _ = x * y := by simp

/-- The counit is an ad-invariant functional. -/
theorem isAdInvariant_counit : IsAdInvariant R (Coalgebra.counit (R := R) (A := A)) := by
  intro x y
  have h : Coalgebra.counit (R := R) (A := A) ∘ₗ adjointAux R y =
      (LinearMap.mulRight R (Coalgebra.counit (R := R) y) ∘ₗ (TensorProduct.rid R R).toLinearMap) ∘ₗ
        TensorProduct.map (Coalgebra.counit (R := R) (A := A))
          (Coalgebra.counit (R := R) (A := A)) := by
    ext a b
    simp [mul_comm, mul_left_comm]
  rw [adjoint_apply, ← LinearMap.comp_apply, h]
  have h' : TensorProduct.map (Coalgebra.counit (R := R) (A := A))
      (Coalgebra.counit (R := R) (A := A)) (Coalgebra.comul x) =
      Coalgebra.counit (R := R) x ⊗ₜ[R] (1 : R) := by
    have := Coalgebra.lTensor_counit_comul (R := R) x
    have h2 : TensorProduct.map (Coalgebra.counit (R := R) (A := A))
        (Coalgebra.counit (R := R) (A := A)) =
        (Coalgebra.counit (R := R) (A := A)).rTensor R ∘ₗ
          (Coalgebra.counit (R := R) (A := A)).lTensor A := by
      ext a b
      simp
    rw [h2, LinearMap.comp_apply, this]
    simp
  simp [h']

end Hopf
