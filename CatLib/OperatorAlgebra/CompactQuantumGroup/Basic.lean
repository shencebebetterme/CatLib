/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.CStar.MinTensor
public import CatLib.OperatorAlgebra.CStar.States
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section
namespace CatLib

/-!
# Woronowicz's conditions on a compact matrix quantum group

A compact matrix quantum group in Woronowicz's general form: a unital C*-algebra `A` with a matrix
`u` whose entries generate it, with `u` and its transpose invertible, and a comultiplication with
`Δ u_ij = ∑ k, u_ik ⊗ u_kj`.  The matrix `u` need not be unitary; `CompactMatrixQuantumGroup`
is the case of a unitary one.

## Main definitions

* `IsCompactMatrixQuantumGroup Δ u`: the conditions.
* `CompactMatrixQuantumGroup.IsHaarState Δ h`: an invariant state.
* `CompactMatrixQuantumGroup.IsUnitaryCorepMatrix Δ v`, `IsIrreducibleMatrix v`: finite-dimensional
  unitary corepresentations and their irreducibility.
* `CompactMatrixQuantumGroup.matrixCoefficients Δ`: the span of the coefficients of the irreducible
  ones.
* `CompactMatrixQuantumGroup.IsHopfStarSubalgebra Δ S`: `Δ` makes the `*`-subalgebra `S` a Hopf
  `*`-algebra.
-/

noncomputable section

open scoped TensorProduct

universe u

/-- Woronowicz's conditions for `(A, Δ, u)` to be a compact matrix quantum group: `A` is not zero,
`u` is a matrix of size at least one whose entries generate a dense `*`-subalgebra,
`Δ u_ij = ∑ k, u_ik ⊗ u_kj`, and `u` and its transpose are invertible.

See more: bdv-ergodic-coactions-with p.20
See more: Maes, Van Daele, Notes on Compact Quantum Groups, arXiv:math/9803122, Proposition 3.8; §7
(after Woronowicz, 1991)
Convention: Woronowicz's general definition, for which SU_q(2) is one: invertibility of the transpose, the same as that of the matrix of adjoints, stands in place of counit and antipode, and u need not be unitary; Banica's Woronowicz algebras (u unitary, a bounded *-antipode) are its special case of Kac type. -/
structure IsCompactMatrixQuantumGroup {A : Type u} [CStarAlgebra A] {n : ℕ}
    (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (u : Matrix (Fin n) (Fin n) A) : Prop where
  /-- The matrix is not empty. -/
  pos : 0 < n
  /-- The algebra is not zero. -/
  nontrivial : Nontrivial A
  /-- The entries generate a dense `*`-subalgebra. -/
  dense_adjoin : Dense
    (StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => u p.1 p.2) : Set A)
  /-- The comultiplication on the entries. -/
  comul_apply : ∀ i j, Δ (u i j) = ∑ k, CStarMinTensor.tmul (u i k) (u k j)
  /-- The matrix is invertible. -/
  isUnit : IsUnit u
  /-- The transposed matrix is invertible. -/
  isUnit_transpose : IsUnit u.transpose

namespace CompactMatrixQuantumGroup

variable {A : Type u} [CStarAlgebra A] (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)

/-- A Haar state: a state `h` with `(id ⊗ h) (Δ a) = h a • 1 = (h ⊗ id) (Δ a)` for every `a`, the
slice maps being the continuous linear maps with `a ⊗ b ↦ h b • a` and `a ⊗ b ↦ h a • b`.

See more: bdv-ergodic-coactions-with p.5
Convention: the slice maps, determined by their values on elementary tensors, are asked to exist, as they do for every state. -/
def IsHaarState (h : A →ₗ[ℂ] ℂ) : Prop :=
  CStarAlgebra.IsState h ∧
    ∃ L R : CStarMinTensor A A →L[ℂ] A,
      (∀ a b, L (CStarMinTensor.tmul a b) = h b • a) ∧
      (∀ a b, R (CStarMinTensor.tmul a b) = h a • b) ∧
      ∀ a, L (Δ a) = h a • 1 ∧ R (Δ a) = h a • 1

/-- A unitary corepresentation on `ℂ^m`: a unitary matrix `v` with `Δ v_ij = ∑ k, v_ik ⊗ v_kj`.

See more: bdv-ergodic-coactions-with p.5
Convention: a finite-dimensional Hilbert space is taken with an orthonormal basis; m = 0 is allowed. -/
structure IsUnitaryCorepMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι A) : Prop where
  /-- The matrix is unitary. -/
  mem_unitary : v ∈ unitary (Matrix ι ι A)
  /-- It is a corepresentation. -/
  comul_apply : ∀ i j, Δ (v i j) = ∑ k, CStarMinTensor.tmul (v i k) (v k j)

/-- A corepresentation matrix is irreducible when it is not empty and the only complex matrices `T`
with `(T ⊗ 1) v = v (T ⊗ 1)` are the multiples of the identity.

See more: bdv-ergodic-coactions-with p.6
Convention: the zero-dimensional corepresentation is not irreducible. -/
def IsIrreducibleMatrix {m : ℕ} (v : Matrix (Fin m) (Fin m) A) : Prop :=
  0 < m ∧ ∀ T : Matrix (Fin m) (Fin m) ℂ,
    T.map (algebraMap ℂ A) * v = v * T.map (algebraMap ℂ A) → ∃ c : ℂ, T = c • 1

/-- The linear span of the entries of all irreducible finite-dimensional unitary corepresentations.

See more: bdv-ergodic-coactions-with p.6 -/
def matrixCoefficients : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ (m : ℕ) (v : Matrix (Fin m) (Fin m) A),
    IsUnitaryCorepMatrix Δ v ∧ IsIrreducibleMatrix v ∧ ∃ i j, v i j = x}

/-- The `*`-subalgebra `S` is a Hopf `*`-algebra under `Δ`: its algebraic tensor square sits inside
`A ⊗ A`, `Δ` maps `S` into it by a `*`-homomorphism, and there are a counit and an antipode that
make `S` a Hopf algebra.

See more: bdv-ergodic-coactions-with p.6 -/
def IsHopfStarSubalgebra (S : StarSubalgebra ℂ A) : Prop :=
  Function.Injective (fun x : S ⊗[ℂ] S => CStarMinTensor.ofAlgTensor A A
      (TensorProduct.map S.subtype.toAlgHom.toLinearMap S.subtype.toAlgHom.toLinearMap x)) ∧
    ∃ (δ : S →⋆ₐ[ℂ] S ⊗[ℂ] S) (ε : S →ₐ[ℂ] ℂ) (σ : S →ₗ[ℂ] S),
      (∀ x : S, CStarMinTensor.ofAlgTensor A A
        (TensorProduct.map S.subtype.toAlgHom.toLinearMap S.subtype.toAlgHom.toLinearMap (δ x)) =
          Δ x) ∧
      (TensorProduct.assoc ℂ S S S).toLinearMap ∘ₗ δ.toAlgHom.toLinearMap.rTensor S ∘ₗ
          δ.toAlgHom.toLinearMap = δ.toAlgHom.toLinearMap.lTensor S ∘ₗ δ.toAlgHom.toLinearMap ∧
      ε.toLinearMap.rTensor S ∘ₗ δ.toAlgHom.toLinearMap = TensorProduct.mk ℂ ℂ S 1 ∧
      ε.toLinearMap.lTensor S ∘ₗ δ.toAlgHom.toLinearMap = (TensorProduct.mk ℂ S ℂ).flip 1 ∧
      LinearMap.mul' ℂ S ∘ₗ σ.rTensor S ∘ₗ δ.toAlgHom.toLinearMap =
        Algebra.linearMap ℂ S ∘ₗ ε.toLinearMap ∧
      LinearMap.mul' ℂ S ∘ₗ σ.lTensor S ∘ₗ δ.toAlgHom.toLinearMap =
        Algebra.linearMap ℂ S ∘ₗ ε.toLinearMap

end CompactMatrixQuantumGroup

end
end CatLib

namespace CatLib

/-!
# Compact matrix quantum groups

A compact matrix quantum group is a unital C*-algebra with a distinguished matrix whose entries
generate it, such that the matrix and its transpose are invertible and
`Δ u_ij = ∑ k, u_ik ⊗ u_kj` defines a `*`-homomorphism into the minimal tensor product.

## Main definitions

* `CompactMatrixQuantumGroup n`: such an algebra with a unitary fundamental matrix of size `n`.
-/

universe u

/-- A compact matrix quantum group in Woronowicz's sense with a unitary fundamental matrix of size
`n`: a unital C*-algebra `A ≠ 0` with a unitary `u ∈ M_n(A)` whose transpose is invertible, whose
entries generate a dense `*`-subalgebra, and with a `*`-homomorphism `Δ : A → A ⊗ A` into the
minimal tensor product with `Δ u_ij = ∑ k, u_ik ⊗ u_kj`.

See more: bdv-ergodic-coactions-with p.20
See more: Maes, Van Daele, Notes on Compact Quantum Groups, arXiv:math/9803122, Proposition 3.8; §7
(after Woronowicz, 1991)
Convention: Woronowicz's general definition with u unitary, as for SU_q(2) and A_o(F): invertibility of the transpose stands in place of counit and antipode, which need not be bounded; Banica's Woronowicz algebras (bounded ε, S(u_ij) = u_ji*) are its special case of Kac type. -/
structure CompactMatrixQuantumGroup (n : ℕ) where
  /-- The C*-algebra of continuous functions on the quantum group. -/
  carrier : Type u
  [cstarAlgebra : CStarAlgebra carrier]
  [nontrivial : Nontrivial carrier]
  /-- The fundamental matrix. -/
  fund : Matrix (Fin n) (Fin n) carrier
  /-- The fundamental matrix is unitary. -/
  fund_mem_unitary : fund ∈ unitary (Matrix (Fin n) (Fin n) carrier)
  /-- The transposed matrix is invertible. -/
  isUnit_transpose : IsUnit fund.transpose
  /-- The entries generate a dense `*`-subalgebra. -/
  dense_adjoin : Dense (StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => fund p.1 p.2) :
    Set carrier)
  /-- The comultiplication. -/
  comul : carrier →⋆ₐ[ℂ] CStarMinTensor carrier carrier
  /-- Its values on the entries of the fundamental matrix. -/
  comul_fund : ∀ i j, comul (fund i j) = ∑ k, CStarMinTensor.tmul (fund i k) (fund k j)

namespace CompactMatrixQuantumGroup

variable {n : ℕ} (G : CompactMatrixQuantumGroup n)

noncomputable instance : CStarAlgebra G.carrier := G.cstarAlgebra
instance : Nontrivial G.carrier := G.nontrivial

/-- A positive-size unitary fundamental matrix gives Woronowicz's
unbundled compactness conditions. -/
theorem isCompact (hn : 0 < n) : IsCompactMatrixQuantumGroup G.comul G.fund :=
  ⟨hn, G.nontrivial, G.dense_adjoin, G.comul_fund,
    Unitary.isUnit_coe (U := ⟨_, G.fund_mem_unitary⟩), G.isUnit_transpose⟩

end CompactMatrixQuantumGroup
