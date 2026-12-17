/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Algebra.Lie.Weights.Basic

/-! # Weight shifts for Lie algebra actions -/

@[expose] public section

namespace CatLib.LieTheory

/-- If `h` acts on `v` with weight `μ` and on `x` by the adjoint weight `α`,
then acting by `x` carries `v` into the weight space of `μ + α`. The
result includes the case where the resulting vector vanishes. -/
theorem lie_weight_shift {k L V : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    {h x : L} {v : V} {μ α : k} (hx : ⁅h, x⁆ = α • x) (hv : ⁅h, v⁆ = μ • v) :
    ⁅h, ⁅x, v⁆⁆ = (μ + α) • ⁅x, v⁆ := by
  rw [leibniz_lie, hx, hv, smul_lie, lie_smul, add_smul, add_comm]

variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- If `x` has adjoint weight `α` for `H` and `v` has weight `μ`, then acting by
`x` gives a vector of weight `μ + α`. This includes the case where the result is zero. -/
theorem lie_mem_weightSpace_add (H : LieSubalgebra K L) {x : L} {v : V}
    {α μ : H → K} (hx : x ∈ LieModule.weightSpace L α)
    (hv : v ∈ LieModule.weightSpace V μ) :
    ⁅x, v⁆ ∈ LieModule.weightSpace V (μ + α) := by
  rw [LieModule.mem_weightSpace] at hx hv ⊢
  intro h
  change ⁅(h : L), ⁅x, v⁆⁆ = (μ h + α h) • ⁅x, v⁆
  exact lie_weight_shift (hx h) (hv h)

end CatLib.LieTheory
