/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:26:31 +08:00
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Clifford matrices with a prescribed anticommutator -/

@[expose] public section
noncomputable section
namespace CatLib
open CliffordAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k I : Type*} [Field k] [Invertible (2 : k)] [Fintype I] [LinearOrder I]

/-- Realize a normalized symmetric form by anticommutators of involutions
in the regular representation, using the exterior basis. -/
theorem clifford_matrices (g : Matrix I I k) (diag : ∀ i, g i i = 1)
    (symm : ∀ i j, g i j = g j i) :
    ∃ s : I → Matrix (Finset I) (Finset I) k, (∀ i, s i * s i = 1) ∧
      ∀ i j, s i * s j + s j * s i = (2 * g i j) • (1 : Matrix (Finset I) (Finset I) k) := by
  let Q := g.toBilin'.toQuadraticMap
  let B := (Pi.basisFun k I).ExteriorAlgebra.map (equivExterior Q).symm
  let F := (LinearMap.toMatrixAlgEquiv B).toAlgHom.comp (Algebra.lmul k (CliffordAlgebra Q))
  let e : I → I → k := fun i => Pi.single i 1
  refine ⟨fun i => F (ι Q (e i)),fun i => ?_,fun i j => ?_⟩
  · rw [← map_mul, ι_sq_scalar,show Q (e i) = 1 from
      (Matrix.toBilin'_single g i i).trans (diag i),map_one,map_one]
  · have p : QuadraticMap.polar Q (e i) (e j) = 2 * g i j := by
      unfold Q e
      rw [LinearMap.BilinMap.polar_toQuadraticMap,Matrix.toBilin'_single,
        Matrix.toBilin'_single,← symm i j,two_mul]
    rw [← map_mul F,← map_mul F,← map_add F,ι_mul_ι_add_swap,p,AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]

end CatLib
