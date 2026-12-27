/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:29:20 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.UniversalRUniqueness
import CatLib.HopfAlgebra.QuantumDouble.UniversalRFactorizable
import CatLib.HopfAlgebra.QuantumDouble.SemisimpleRibbon

open CatLib CatLib.QuantumDouble CategoryTheory WithConv
open scoped TensorProduct RingTheory.LinearMap

noncomputable section

universe u v
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra

example : QuasitriangularStructure k (Presented k H) := presentedQuasitriangular k H

example {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    (quasitriangular k H).R.val =
      ∑ n, ofAlgebra k H (b n) ⊗ₜ[k] ofDual k H (toConv (b.coord n)) :=
  universalR_eq_sum k H b

example {A : Type v} [Ring A] [HopfAlgebra k A]
    (i : H →ₐc[k] A) (j : WithConv (Module.Dual k H) →ₐc[k] A)
    (q : QuasitriangularStructure k A) (eq : q.R = canonicalImage k H i.toAlgHom j.toAlgHom)
    (bij : Function.Bijective (OrderedPresentation.ordered i.toAlgHom j.toAlgHom))
    (s t : H ⊗[k] WithConv (Module.Dual k H)) :
    (LinearEquiv.ofBijective _ bij).symm
      (OrderedPresentation.ordered i.toAlgHom j.toAlgHom s * OrderedPresentation.ordered i.toAlgHom j.toAlgHom t) =
      (orderedEquiv k H).symm (orderedEquiv k H s * orderedEquiv k H t) :=
  multiplication_of_quasitriangular k H i j q eq bij s t

example : Function.Bijective (drinfeldMap k H) := drinfeldMap_bijective k H
example (h : 1 < Module.finrank k H) : ¬ (quasitriangular k H).IsTriangular :=
  not_isTriangular k H h

#print axioms canonicalImage_eq_sum
#print axioms canonicalImage_deltaFirst
#print axioms canonicalImage_deltaLast
#print axioms universalR_apply
#print axioms quasitriangular
#print axioms presentedQuasitriangular
#print axioms map_presentedR
#print axioms canonical_intertwiner_expansion
#print axioms cross_of_canonical_intertwiner
#print axioms equivOfCanonicalIntertwiner
#print axioms multiplication_of_quasitriangular
#print axioms drinfeldEquiv_apply
#print axioms drinfeldMap_bijective
#print axioms not_isTriangular

example : (tensorModelStructure k H).R.val = Hopf.DrinfeldDouble.rMatrix k H := rfl

example (φ : WithConv (Module.Dual k H)) :
    dualInclusionBialgHom k H φ = Hopf.DrinfeldDouble.inlAlgHom k H φ := rfl

-- The two inclusions and their ordered products commute with the comparison.
example (x : H) (φ : WithConv (Module.Dual k H)) :
    tensorModel k H (ofDual k H φ * ofAlgebra k H x) =
      Hopf.DrinfeldDouble.inl k H φ * Hopf.DrinfeldDouble.inr k H x := by
  rw [map_mul, tensorModel_ofDual, tensorModel_ofAlgebra]

example (m : HopfModulus k H) :
    Nonempty (presentedQuasitriangular k H).RepRibbon ↔ m.HasRibbonRoot :=
  presented_repRibbon_iff m

example [CharZero k] [IsSemisimpleRing H] : Nonempty (quasitriangular k H).RibbonElement :=
  hasRibbon k H

#print axioms bialgebraComparison
#print axioms tensorModel_mapsR
#print axioms presentedTensorModel_mapsR
#print axioms tensorModel_center_fiberEquivalent
#print axioms ribbon_iff
#print axioms repRibbon_iff
#print axioms HopfModulus.hasRibbonRoot_of_involutive
#print axioms hasRepRibbon
