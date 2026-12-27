/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:17:03 +08:00
-/
import CatLib.OperatorAlgebra.CompactQuantumGroup.SUq
import CatLib.OperatorAlgebra.CompactQuantumGroup.Haar
import CatLib.OperatorAlgebra.CompactQuantumGroup.Decomposition
import CatLib.OperatorAlgebra.CompactQuantumGroup.HopfAlgebra

open CatLib CatLib.CompactMatrixQuantumGroup

example (q : ℝ) (hq : q ≠ 0) :
    ∃! h : (SUq q hq).carrier →ₗ[ℂ] ℂ, IsHaarState (SUq q hq).comul h :=
  existsUnique_isHaarState ((SUq q hq).isCompact two_pos)

#print axioms CatLib.CompactMatrixQuantumGroup.suq_isCompactMatrixQuantumGroup
#print axioms CatLib.CompactMatrixQuantumGroup.existsUnique_isHaarState
#print axioms CatLib.CompactMatrixQuantumGroup.exists_irreducible_decomposition
#print axioms CatLib.CompactMatrixQuantumGroup.exists_hopfStarSubalgebra_matrixCoefficients

example {A : Type*} [CStarAlgebra A] [Nontrivial A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : IsCompactMatrixQuantumGroup Δ u) :
    ∃ S : StarSubalgebra ℂ A, Dense (S : Set A) ∧ Nonempty (HopfAlgebra ℂ S) := by
  obtain ⟨S, _, hd, hS⟩ := exists_hopfStarSubalgebra_matrixCoefficients hu
  exact ⟨S, hd, ⟨hS.hopf⟩⟩

#print axioms CatLib.CompactMatrixQuantumGroup.IsHopfStarSubalgebra.comul_inclusion
