/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The dual of a comodule over a Hopf algebra, and the dual representation of the dual Hopf algebra.
-/
public import CatLib.HopfAlgebra.DualHopfAlgebra
public import CatLib.HopfAlgebra.Representation
public import CatLib.HopfAlgebra.Comodule.Dual
public import CatLib.HopfAlgebra.Comodule.FunctionalAction

@[expose] public section
/-! # Duals of comodules and dual representations -/

open scoped TensorProduct

universe u v

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A] {d : ℕ}

/-- On the comodule of a matrix of coefficients `c`, a linear form `φ` acts by the matrix
`(φ (c i j))`: the `j`-th basis vector goes to the vector with coordinates `φ (c i j)`. -/
theorem act_ofMatrix_single (φ : A →ₗ[k] k) (c : Fin d → Fin d → A)
    (hc : IsComatrix (k := k) c) (j i : Fin d) :
    act φ (ofMatrix c hc) (Pi.single j (1 : k)) i = φ (c i j) := by
  rw [act_apply, ofMatrix_coact_single]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The action of a linear form on the comodule of a matrix, in coordinates. -/
theorem act_ofMatrix_apply (φ : A →ₗ[k] k) (c : Fin d → Fin d → A)
    (hc : IsComatrix (k := k) c) (x : Fin d → k) (i : Fin d) :
    act φ (ofMatrix c hc) x i = ∑ j, φ (c i j) * x j := by
  have hx : x = ∑ j, x j • (Pi.single j (1 : k) : Fin d → k) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, act_ofMatrix_single, smul_eq_mul, mul_comm]

end Coalgebra

section Hopf

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [HopfAlgebra k A] {d : ℕ}
  {c : Fin d → Fin d → A}

end Hopf

section FiniteHopf

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {d : ℕ} {c : Fin d → Fin d → A}

end FiniteHopf

end FDComod
