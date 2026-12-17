/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:59:28 +08:00
-/
module

public import CatLib.HopfAlgebra.AntipodeComultiplication

/-! # Cocommutativity and the square of the antipode (EGNO 5.3.17(ii)) -/

@[expose] public section
namespace CatLib
open Coalgebra HopfAlgebra WithConv
open scoped RingTheory.LinearMap

/-- In a cocommutative Hopf algebra, precomposing the convolution inverse
identity with the antipode shows that its square is the identity.
No finite-dimensionality or bijectivity hypothesis is needed. -/
theorem antipode_sq_of_cocomm (k H : Type*) [CommSemiring k] [Semiring H]
    [HopfAlgebra k H] [IsCocomm k H] : antipode k (A := H) ^ 2 = 1 := by
  let s : H →ₗc[k] H := {
    toLinearMap := antipode k
    counit_comp := counit_comp_antipode
    map_comp_comul := by
      rw [comul_antipode_reverse]
      ext x
      simp }
  have h := congrArg (s.convPrecomp (A := H)) (LinearMap.id_mul_antipode (R := k) (C := H))
  rw [map_mul, map_one] at h
  exact congrArg ofConv (left_inv_eq_right_inv LinearMap.id_mul_antipode h).symm

end CatLib
