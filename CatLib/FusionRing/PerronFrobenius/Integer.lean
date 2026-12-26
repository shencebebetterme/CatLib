/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.LinearAlgebra.MatrixSpectrum
public import CatLib.FusionRing.PerronFrobenius.Basic

@[expose] public section
/-! # The Perron root of an integer matrix -/

open Matrix Polynomial

namespace PerronFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Perron root of an integer matrix with entries `≥ 0` is a root of its characteristic
polynomial. -/
theorem aeval_perronRoot_charpoly [Nonempty n] (N : Matrix n n ℤ) (hN : ∀ i j, 0 ≤ N i j) :
    aeval (perronRoot (N.map (Int.castRingHom ℝ))) N.charpoly = 0 := by
  set B : Matrix n n ℝ := N.map (Int.castRingHom ℝ) with hB
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => by
    simp only [hB, Matrix.map_apply, eq_intCast]
    exact_mod_cast hN i j
  obtain ⟨x, hx, hxeq⟩ := exists_eigenvector_mem_stdSimplex hBnn
  have hx0 : x ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_pos_of_mem_stdSimplex hx
    exact fun h => hj.ne' (by rw [h]; rfl)
  exact CatLib.aeval_charpoly_of_mulVec N hx0 hxeq

/-- The Perron root of an integer matrix with entries `≥ 0` is an algebraic integer. -/
theorem isIntegral_perronRoot [Nonempty n] (N : Matrix n n ℤ) (hN : ∀ i j, 0 ≤ N i j) :
    IsIntegral ℤ (perronRoot (N.map (Int.castRingHom ℝ))) :=
  ⟨N.charpoly, Matrix.charpoly_monic N, by
    rw [← Polynomial.aeval_def]
    exact aeval_perronRoot_charpoly N hN⟩

end PerronFrobenius
