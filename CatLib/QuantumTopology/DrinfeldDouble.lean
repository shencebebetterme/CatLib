/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:55:04 +08:00
-/
module

public import CatLib.QuantumTopology.HopfRibbon
public import CatLib.QuantumTopology.DoubleInclusions
public import CatLib.HopfAlgebra.QuantumDouble.CanonicalComparison
public import CatLib.HopfAlgebra.QuantumDouble.SimpleDimension

/-! # Three realizations of the quasitriangular Drinfeld double

The tensor-product model of R857–859 uses the opposite order for the two
factors. We compare its canonical tensor and inclusions, so the isomorphism
respects both embeddings as well as the coproduct and the antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open WithConv Hopf.DrinfeldDouble QuasitriangularStructure
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "A₀" => Hopf.DrinfeldDouble k H
attribute [local instance] dualCopHopfAlgebra

/-- The equivalence from the reconstructed to the tensor-product model. -/
def tensorModel : reconstructed k H ≃ₐc[k] (A₀) :=
  bialgebraComparison k H (inrBialgHom k H) (dualInclusionBialgHom k H)
    (tensorModel_intertwines k H) (tensorModel_ordered k H)

@[simp] theorem tensorModel_ofAlgebra (x : H) :
    tensorModel k H (ofAlgebra k H x) = inr k H x :=
  algebraComparison_left k H _ _ (tensorModel_intertwines k H) (tensorModel_ordered k H) x

@[simp] theorem tensorModel_ofDual (φ : D) :
    tensorModel k H (ofDual k H φ) = inl k H φ :=
  algebraComparison_right k H _ _ (tensorModel_intertwines k H) (tensorModel_ordered k H) φ

/-- The same comparison on generators and relations. -/
def presentedTensorModel : Presented k H ≃ₐc[k] (A₀) :=
  (doubleEquiv k H).trans (tensorModel k H)

theorem tensorModel_universalR :
    TensorProduct.map (tensorModel k H).toAlgEquiv.toLinearMap
      (tensorModel k H).toAlgEquiv.toLinearMap (universalR k H).val = rMatrix k H :=
  (map_comparison_R k H _ _ (tensorModel_intertwines k H) (tensorModel_ordered k H)).trans
    (tensorModel_R k H)

def tensorModelStructure : QuasitriangularStructure k (A₀) :=
  ofUniversalRMatrix (isUniversalRMatrix_rMatrix k H)

@[simp] theorem tensorModelStructure_R : (tensorModelStructure k H).R.val = rMatrix k H :=
  ofUniversalRMatrix_val _

theorem tensorModel_mapsR :
    MapsR (quasitriangular k H) (tensorModelStructure k H) (tensorModel k H) :=
  (tensorModel_universalR k H).trans (tensorModelStructure_R k H).symm

theorem doubleEquiv_mapsR :
    MapsR (presentedQuasitriangular k H) (quasitriangular k H) (doubleEquiv k H) :=
  map_presentedR k H

theorem presentedTensorModel_mapsR :
    MapsR (presentedQuasitriangular k H) (tensorModelStructure k H) (presentedTensorModel k H) :=
  (doubleEquiv_mapsR k H).trans (tensorModel_mapsR k H)

/-- The comparison is over the same vector space functor. -/
theorem tensorModel_center_fiberEquivalent :
    FiberEquivalent k (fiber k H) (FiniteModuleRep.forget k (A₀)) :=
  (reconstruction k H).trans (FiniteModuleRep.restrict_fiberEquivalent k (tensorModel k H).symm)

end CatLib.QuantumDouble
