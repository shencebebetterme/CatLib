/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:48:09 +08:00
-/
import CatLib.HopfAlgebra.Radford.SmashCoproduct
import CatLib.HopfAlgebra.Radford.YetterDrinfeld
import CatLib.HopfAlgebra.Radford.PointedBosonization

open CatLib CatLib.RadfordBiproduct
open scoped TensorProduct

noncomputable section

section
variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
    [Semiring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h, π (i h) = h)

example : letI := coalgebra i π split; A →ₗc[k] (projection i π).range :=
  projectionCoalgHom i π split

#print axioms coinvariants_leftCoideal
#print axioms coalgebra
#print axioms projectionCoalgHom
#print axioms projectionCoalgHom_surjective
end

section
variable {k A K : Type*} [Field k] [Ring A] [Bialgebra k A]
    [Ring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h, π (i h) = h)

example : LeftCoaction k K (projection i π).range := leftCoaction i π split

example : YetterDrinfeld.Compatible k K (leftCoaction i π split).coact (action i π split) :=
  compatible i π split

example (b : (projection i π).range) (h : K) :
    Coalgebra.comul (R := k) (normalEquiv i π split (b ⊗ₜ[k] h)) = insertCoefficient i π
      ((projectedCoaction i π).lTensor (projection i π).range (projectedComul i π b.val)) *
        TensorProduct.map i.toLinearMap i.toLinearMap (Coalgebra.comul h) :=
  normalForm_comul i π split b h

#print axioms leftCoaction
#print axioms compatible
#print axioms comul_coinvariant
#print axioms normalForm_comul
end

#print axioms coinvariantAntipode
#print axioms coinvariantAntipode_convolution
#print axioms bosonizationEquiv
#print axioms bosonization_mul
#print axioms bosonization_comul
#print axioms bosonization_antipode
#print axioms pointedBosonizationEquiv
#print axioms projectedComul_mul
#print axioms projectedComul_colinear
#print axioms coinvariantAntipode_colinear
#print axioms coinvariantAntipode_action
#print axioms braidedHopfAlgebra
#print axioms pointedBraidedHopfAlgebra

section
variable {k A K : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring K] [HopfAlgebra k K]
    (i : K →ₐc[k] A) (π : A →ₐc[k] K) (split : ∀ h : K, π (i h) = h)

example : letI : Coalgebra k (rangeAlgebra i π split) := coalgebra i π split
    YetterDrinfeld.BraidedHopfAlgebra k K (rangeAlgebra i π split) :=
  braidedHopfAlgebra i π split

example : Bosonization i π split ≃ₐc[k] A := bosonizationEquiv i π split
example : HopfAlgebra k (Bosonization i π split) := inferInstance
end

