/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:17:17 +08:00
-/
import CatLib.HopfAlgebra.Radford.Multiplication

open CatLib.RadfordBiproduct
open scoped TensorProduct

variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
    [Semiring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h, π (i h) = h)

example : (coinvariants π).toSubmodule = (projection i π).range := coinvariants_toSubmodule i π split

example (b : (projection i π).range) (h : K) :
    normalEquiv i π split (b ⊗ₜ[k] h) = b.val * i h := normalEquiv_tmul i π split b h

#print axioms projection_convolution
#print axioms mem_range_iff_coaction
#print axioms coinvariants_toSubmodule
#print axioms normalEquiv
#print axioms action
#print axioms cross_relation
#print axioms normalForm_mul

