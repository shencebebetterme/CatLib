/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Data.Matrix.Basic

/-! # Coefficient matrices of coalgebras

The matrix of a coaction in a chosen basis is a comatrix. Its tensor
product with a second coaction uses the products of the entries.
-/

@[expose] public section
open Coalgebra TensorProduct

namespace Hopf

variable {k H : Type*} {ι κ : Type*}

section
variable [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
variable [Fintype ι] [DecidableEq ι]

variable (k) in
/-- A matrix of elements of a coalgebra with `Δ Mᵢⱼ = ∑ Mᵢₗ ⊗ Mₗⱼ` and `ε Mᵢⱼ = δᵢⱼ`. -/
structure IsComatrix (M : Matrix ι ι H) : Prop where
  /-- The coproduct of an entry is a matrix product. -/
  comul_eq : ∀ i j, comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j
  /-- The counit of the matrix is the identity matrix. -/
  counit_eq : ∀ i j, counit (R := k) (M i j) = if i = j then 1 else 0

end

section
variable [Mul H]

/-- The comatrix of a tensor product of two comodules: the entry at `((i, a), (j, b))` is
`M i j * N a b`. -/
def comatrixProd (M : Matrix ι ι H) (N : Matrix κ κ H) : Matrix (ι × κ) (ι × κ) H :=
  Matrix.of fun x y => M x.1 y.1 * N x.2 y.2

/-- An entry of the comatrix of a tensor product. -/
@[simp]
theorem comatrixProd_apply (M : Matrix ι ι H) (N : Matrix κ κ H) (x y : ι × κ) :
    comatrixProd M N x y = M x.1 y.1 * N x.2 y.2 := rfl

end

namespace IsComatrix

variable [CommSemiring k] [Semiring H] [Bialgebra k H]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : Matrix ι ι H} {N : Matrix κ κ H}

/-- The tensor product of two comodules is a comodule. -/
theorem prod (hM : IsComatrix k M) (hN : IsComatrix k N) :
    IsComatrix k (comatrixProd M N) where
  comul_eq x y := by
    rw [comatrixProd_apply, Bialgebra.comul_mul, hM.comul_eq, hN.comul_eq, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    simp
  counit_eq x y := by
    rw [comatrixProd_apply, Bialgebra.counit_mul, hM.counit_eq, hN.counit_eq,
      ite_zero_mul_ite_zero, mul_one]
    exact if_congr Prod.ext_iff.symm rfl rfl

/-- A comatrix may be reindexed. -/
theorem reindex (hM : IsComatrix k M) (e : κ ≃ ι) : IsComatrix k (M.submatrix e e) where
  comul_eq a b := by
    simp only [Matrix.submatrix_apply, hM.comul_eq]
    exact (e.sum_comp fun l => M (e a) l ⊗ₜ[k] M l (e b)).symm
  counit_eq a b := by simp [hM.counit_eq]

end IsComatrix

end Hopf
