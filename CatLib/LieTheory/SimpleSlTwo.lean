/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:10:08 +08:00
-/
module

public import CatLib.LieTheory.SpecialLinear
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Simplicity of the three-dimensional special linear Lie algebra -/

@[expose] public section

namespace CatLib.LieTheory

open LieAlgebra

/-- A three-dimensional Lie algebra with nondegenerate Killing form is simple.
A decomposition into two nonzero complementary ideals would have a one-dimensional
summand, which is abelian. -/
theorem isSimple_of_isKilling_of_finrank_three {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    (hd : Module.finrank K L = 3) : IsSimple K L := by
  have small (I : LieIdeal K L) (h : Module.finrank K I ≤ 1) : I = ⊥ := by
    obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h
    have : IsLieAbelian I := by
      constructor
      intro x y
      obtain ⟨a, rfl⟩ := hv x
      obtain ⟨b, rfl⟩ := hv y
      simp [smul_lie, lie_smul]
    exact IsKilling.ideal_eq_bot_of_isLieAbelian I
  constructor
  · intro I
    have hc := I.isCompl_killingCompl
    have h := Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr hc)
    change Module.finrank K I + Module.finrank K I.killingCompl = Module.finrank K L at h
    by_cases hi : Module.finrank K I ≤ 1
    · exact Or.inl (small I hi)
    · exact Or.inr (eq_top_of_isCompl_bot (small I.killingCompl (by omega) ▸ hc))
  · have := Module.nontrivial_of_finrank_pos (R := K) (M := L) (by omega)
    exact (IsKilling.isLieAbelian_iff_subsingleton K (L := L)).not.mpr (not_subsingleton L)

/-- The trace-zero two-by-two matrices have dimension three. -/
theorem finrank_slTwo (K : Type*) [Field K] :
    Module.finrank K (SpecialLinear.sl (Fin 2) K) = 3 := by
  have ht : Matrix.traceLinearMap (Fin 2) K K ≠ 0 := by
    intro h
    have hs := LinearMap.congr_fun h (Matrix.single (0 : Fin 2) 0 (1 : K))
    change Matrix.trace (Matrix.single (0 : Fin 2) 0 (1 : K)) = 0 at hs
    simp [Matrix.trace_single_eq_same] at hs
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero ht
  change Module.finrank K (Matrix.traceLinearMap (Fin 2) K K).ker = 3
  rw [Module.finrank_matrix] at h
  simp at h
  omega

/-- Over an algebraically closed field of characteristic zero, `sl₂` is simple. -/
theorem slTwo_isSimple (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    IsSimple K (SpecialLinear.sl (Fin 2) K) := by
  have := specialLinear_semisimple (n := Fin 2) (K := K)
  exact isSimple_of_isKilling_of_finrank_three (finrank_slTwo K)

/-- The adjoint representation of `sl₂` is irreducible (Kirillov, Example 5.38). -/
theorem slTwo_adjoint_irreducible (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (SpecialLinear.sl (Fin 2) K) := by
  have := slTwo_isSimple K
  infer_instance

end CatLib.LieTheory
