/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:48:09 +08:00
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Crossed modules of groups -/

@[expose] public section
namespace CatLib

/-- A homomorphism together with an equivariant action satisfying the Peiffer identity. -/
structure CrossedModule (M P : Type*) [Group M] [Group P] where
  boundary : M →* P
  action : P →* MulAut M
  equivariant (g : P) (m : M) : boundary (action g m) = g * boundary m * g⁻¹
  peiffer (m n : M) : action (boundary m) n = m * n * m⁻¹

/-- An isomorphism of crossed modules inducing the identity on the base. -/
structure CrossedModule.IsoOver {M N P : Type*} [Group M] [Group N] [Group P]
    (A : CrossedModule M P) (B : CrossedModule N P) extends M ≃* N where
  boundary (m : M) : B.boundary (toMulEquiv m) = A.boundary m
  action (g : P) (m : M) : toMulEquiv (A.action g m) = B.action g (toMulEquiv m)

namespace CrossedModule
variable {M P : Type*} [Group M] [Group P] (D : CrossedModule M P)

theorem ker_central (m : M) (h : m ∈ D.boundary.ker) (n : M) : Commute m n := by
  have e := D.peiffer m n
  rw [MonoidHom.mem_ker.mp h,map_one] at e
  exact (mul_inv_eq_iff_eq_mul.mp e.symm)

theorem range_normal : D.boundary.range.Normal where
  conj_mem x hx g := by
    obtain ⟨m,rfl⟩ := hx
    exact ⟨_,D.equivariant g m⟩

end CrossedModule
end CatLib
