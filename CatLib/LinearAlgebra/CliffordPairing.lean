/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Dual

/-! # Clifford relations on a space and its dual -/

@[expose] public section

namespace CatLib

/-- For a vector `v` and a linear functional `φ`, their Clifford generators have
anticommutator `φ v` (Definition 7.10.3). For a Tate space restrict `φ` to its
continuous dual. -/
theorem clifford_vector_covector {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : V) (φ : Module.Dual K V) :
    let Q := QuadraticForm.dualProd K V
    CliffordAlgebra.ι Q (0, v) * CliffordAlgebra.ι Q (φ, 0) +
      CliffordAlgebra.ι Q (φ, 0) * CliffordAlgebra.ι Q (0, v) =
      algebraMap K (CliffordAlgebra Q) (φ v) := by
  dsimp only
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  simp [QuadraticMap.polar]

end CatLib
