/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:48 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CyclotomicTransfer
public import CatLib.FusionRing.MatrixModel

/-! # EGNO 9.3.13 over an algebraic closure of ℚ

The arithmetic part of the problem can be posed entirely for matrices
over a single algebraic closure of ℚ. The reduction uses the integral
simple basis, specialization preserving the full character and the
cyclotomic trace theorem. A cyclotomic model with this character suffices
to recover an actual basis of the original representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open CategoryTheory Module ActionSpan
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C]
    {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V] [Nontrivial V]
    (ρ : GrothendieckRing C →+* Module.End L V)
    (irr : ∀ U : Submodule L V,
      (∀ a : GrothendieckRing C, ∀ v ∈ U, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤)

include irr in
/-- A splitting theorem for irreducible algebraic matrices with cyclotomic
trace implies the general field-of-definition assertion of 9.3.13. -/
theorem cyclotomic_basis_of_algebraic_matrix
    (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (split : ∀ n : ℕ, 0 < n →
      ∀ N : GrothendieckRing C →+* Matrix (Fin n) (Fin n) Ω,
        (∀ U : Submodule Ω (Fin n → Ω), (∀ a, ∀ v ∈ U, matrixAction N a v ∈ U) →
          U = ⊥ ∨ U = ⊤) →
        ∀ (m : ℕ) (z : Ω), 0 < m → IsPrimitiveRoot z m → (∀ a, (N a).trace ∈ ℚ⟮z⟯) →
        ∃ (d : ℕ) (u : Ω), 0 < d ∧ IsPrimitiveRoot u d ∧
          ∃ M : GrothendieckRing C →+* Matrix (Fin n) (Fin n) Ω,
            (∀ a, (M a).trace = (N a).trace) ∧ (∀ a i j, M a i j ∈ ℚ⟮u⟯)) :
    ∃ d : ℕ, ∃ u : L, 0 < d ∧ IsPrimitiveRoot u d ∧
      ∃ b : Basis (Fin (finrank L V)) L V,
        ∀ a i j, LinearMap.toMatrix b b (ρ a) i j ∈ ℚ⟮u⟯ := by
  let := SimpleClass.fintype k C
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨n, hn, N, f, ht, hN⟩ := algebraic_matrix ρ irr (simpleBasis k) Ω
  obtain ⟨m, z, hm, hz, tr⟩ := representation_traces_cyclotomic k (matrixAction N)
  have field (a) : (N a).trace ∈ ℚ⟮z⟯ := by
    have le : Algebra.adjoin ℤ ({z} : Set Ω) ≤ ℚ⟮z⟯.toSubalgebra.restrictScalars ℤ := by
      apply Algebra.adjoin_le
      rintro _ ⟨rfl⟩
      exact IntermediateField.mem_adjoin_simple_self ℚ z
    rw [← Matrix.trace_toLin'_eq]
    exact le (tr a)
  obtain ⟨d, u, hd, hu, M, eq, coeff⟩ := split n hn N hN m z hm hz field
  exact ⟨d, f u, hd, hu.map_of_injective f.injective,
    basis_of_matrix_model ρ irr M f (fun a => (congrArg f (eq a)).trans (ht a)) coeff⟩

end CatLib.FusionCategory
