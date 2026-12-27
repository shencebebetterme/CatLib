/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.CompactQuantumGroup.Unitary

public import CatLib.OperatorAlgebra.CompactQuantumGroup.FreeOrthogonal.Power
public import CatLib.OperatorAlgebra.CompactQuantumGroup.UnitaryCorep
public import CatLib.LinearAlgebra.MatrixFamily.Intertwiner

@[expose] public section
namespace CatLib

open MatrixFamily

/-!
# Corepresentation matrices over arbitrary finite index sets

A unitary matrix over the algebra of a compact matrix quantum group is a corepresentation matrix
when the comultiplication sends it to the product of its two legs.  Tensor powers of the
fundamental matrix, block sums, Kronecker products and compressions along intertwining frames
are such matrices, and those indexed by `Fin m` are corepresentations.
-/

namespace FreeOrth

open Matrix CStarMinTensor
open scoped Kronecker

universe u

variable {n : ℕ} (G : CompactMatrixQuantumGroup.{u} n)

/-- A unitary matrix which the comultiplication sends to the product of its two legs. -/
abbrev IsCorepMat {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι G.carrier) :=
  CompactMatrixQuantumGroup.IsUnitaryCorepMatrix G.comul v

variable {G} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open CompactMatrixQuantumGroup.Haar

theorem IsCorepMat.comul_eq {v : Matrix ι ι G.carrier} (hv : IsCorepMat G v) :
    v.map G.comul = v.map (inl G.carrier G.carrier) * v.map (inr G.carrier G.carrier) :=
  isComulMat_iff.mp hv.comul_apply

theorem IsCorepMat.of_eq {v : Matrix ι ι G.carrier}
    (hu : v ∈ _root_.unitary (Matrix ι ι G.carrier))
    (h : v.map G.comul = v.map (inl G.carrier G.carrier) * v.map (inr G.carrier G.carrier)) :
    IsCorepMat G v :=
  ⟨hu, isComulMat_iff.mpr h⟩

/-- The fundamental matrix is a corepresentation matrix. -/
theorem IsCorepMat.fund : IsCorepMat G G.fund :=
  ⟨G.fund_mem_unitary, G.comul_fund⟩

/-- The corepresentation of a corepresentation matrix indexed by `Fin m`. -/
def IsCorepMat.toUnitaryCorep {m : ℕ} {v : Matrix (Fin m) (Fin m) G.carrier}
    (hv : IsCorepMat G v) : UnitaryCorep G where
  dim := m
  mat := v
  corep := hv

/-- The identity matrix is a corepresentation matrix. -/
theorem IsCorepMat.one : IsCorepMat G (1 : Matrix ι ι G.carrier) :=
  .of_eq (one_mem _) (by simp [Matrix.map_one])

/-- Renumbering the indices of a corepresentation matrix. -/
theorem IsCorepMat.submatrix {v : Matrix ι ι G.carrier} (hv : IsCorepMat G v) (e : κ ≃ ι) :
    IsCorepMat G (v.submatrix e e) := by
  exact ⟨Matrix.submatrix_equiv_mem_unitary.mpr hv.mem_unitary,
    IsComulMat.reindex hv.comul_apply e.symm⟩

/-- Kronecker products of corepresentation matrices are corepresentation matrices. -/
theorem IsCorepMat.kronecker {v : Matrix ι ι G.carrier} {w : Matrix κ κ G.carrier}
    (hv : IsCorepMat G v) (hw : IsCorepMat G w) : IsCorepMat G (v ⊗ₖ w) := by
  exact ⟨kronecker_mem_unitary hv.mem_unitary hw.mem_unitary,
    IsComulMat.kronecker hv.comul_apply hw.comul_apply⟩

/-- The tensor powers of a corepresentation matrix are corepresentation matrices. -/
theorem IsCorepMat.wordPow {m : ℕ} {w : Matrix (Fin m) (Fin m) G.carrier} (hw : IsCorepMat G w)
    (k : ℕ) : IsCorepMat G (FreeOrth.wordPow w k) := by
  induction k with
  | zero => rw [wordPow_zero]; exact .one
  | succ k ih =>
    rw [wordPow_add]
    refine (ih.kronecker ?_).submatrix _
    have e : FreeOrth.wordPow w 1 = w.submatrix (Equiv.funUnique (Fin 1) (Fin m))
        (Equiv.funUnique (Fin 1) (Fin m)) := by
      ext I J
      exact wordPow_one_apply _ I J
    rw [e]
    exact hw.submatrix _

/-- Block sums of corepresentation matrices are corepresentation matrices. -/
theorem IsCorepMat.blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {σ : o → Type*}
    [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] {v : ∀ a, Matrix (σ a) (σ a) G.carrier}
    (hv : ∀ a, IsCorepMat G (v a)) : IsCorepMat G (Matrix.blockDiagonal' v) := by
  refine .of_eq (Unitary.mem_iff.2 ⟨?_, ?_⟩) ?_
  · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one]
    exact congrArg _ (funext fun a => (Unitary.mem_iff.1 (hv a).mem_unitary).1)
  · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one]
    exact congrArg _ (funext fun a => (Unitary.mem_iff.1 (hv a).mem_unitary).2)
  · rw [blockDiagonal'_map _ _ (map_zero _), blockDiagonal'_map _ _ (map_zero _),
      blockDiagonal'_map _ _ (map_zero _), ← blockDiagonal'_mul]
    exact congrArg _ (funext fun a => (hv a).comul_eq)

/-- The compression of a corepresentation matrix along an isometry whose range projection
intertwines is a corepresentation matrix, and the isometry intertwines it. -/
theorem IsCorepMat.compress {w : Matrix κ κ G.carrier} (hw : IsCorepMat G w) {V : Matrix κ ι ℂ}
    (hV : Vᴴ * V = 1) (hP : V * Vᴴ ∈ intertwiners w w) :
    IsCorepMat G (MatrixFamily.compress V w) ∧ V ∈ intertwiners (MatrixFamily.compress V w) w := by
  obtain ⟨hu, hint⟩ := compress_mem hw.mem_unitary hV hP
  exact ⟨⟨hu, IsComulMat.scalarMat_mul_mul hw.comul_apply Vᴴ V hP
    (by rw [← Matrix.mul_assoc, hV, Matrix.one_mul])⟩, hint⟩

end FreeOrth
