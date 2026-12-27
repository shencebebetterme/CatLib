/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:43:19 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.CanonicalComparison
public import CatLib.HopfAlgebra.DrinfeldDoubleInclusion
public import CatLib.HopfAlgebra.Quantum.RibbonEquations
import CatLib.HopfAlgebra.DoubleFactorizable

/-! # Three realizations of the quasitriangular Drinfeld double

The tensor-product model of R857–859 uses the opposite order for the two
factors. We compare its canonical tensor and inclusions, so the isomorphism
respects both embeddings as well as the coproduct and the antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra WithConv Hopf.DrinfeldDouble QuasitriangularStructure
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "A₀" => Hopf.DrinfeldDouble k H
attribute [local instance] dualCopHopfAlgebra

/-- The inclusion of the coopposite dual into the tensor-product double. -/
def dualInclusionBialgHom : D →ₐc[k] (A₀) :=
  BialgHom.ofAlgHom (show D →ₐ[k] (A₀) from inlAlgHom k H)
    (AlgHom.ext fun φ => by
      change (TensorProduct.lid k k).toLinearMap
        (Hopf.Dual.counit k H φ ⊗ₜ[k] Coalgebra.counit (R := k) (1 : H)) = φ.ofConv 1
      rw [Bialgebra.counit_one]
      exact mul_one _)
    (AlgHom.ext fun φ => (comul_inl k H φ).symm)

@[simp] theorem dualInclusionBialgHom_apply (φ : D) :
    dualInclusionBialgHom k H φ = inl k H φ := rfl

local notation "i₀" => BialgHom.toAlgHom (inrBialgHom k H)
local notation "j₀" => BialgHom.toAlgHom (dualInclusionBialgHom k H)

theorem tensorModel_ordered :
    Function.Bijective (OrderedPresentation.ordered i₀ j₀) := by
  have eq : OrderedPresentation.ordered i₀ j₀ = mulInrInl k H := by
    apply TensorProduct.ext'
    intro x y
    rfl
  rw [eq]
  exact mulInrInl_bijective k H

theorem tensorModel_R : (canonicalImage k H i₀ j₀).val = rMatrix k H := by
  let b := Module.finBasis k H
  rw [canonicalImage_eq_sum k H b, rMatrix_eq_sum k H b]
  rfl

def tensorModelStructure : QuasitriangularStructure k (A₀) :=
  ofUniversalRMatrix (isUniversalRMatrix_rMatrix k H)

@[simp] theorem tensorModelStructure_R : (tensorModelStructure k H).R.val = rMatrix k H := rfl

theorem tensorModel_intertwines (a : H) :
    (canonicalImage k H i₀ j₀).val * Algebra.TensorProduct.map i₀ i₀ (Coalgebra.comul a) =
      Algebra.TensorProduct.map i₀ i₀ (TensorProduct.comm k H H (Coalgebra.comul a)) *
        (canonicalImage k H i₀ j₀).val :=
  intertwines_of_quasitriangular k H _ _ (tensorModelStructure k H)
    (Units.ext (tensorModel_R k H).symm) a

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

theorem tensorModel_mapsR :
    MapsR (quasitriangular k H) (tensorModelStructure k H) (tensorModel k H) :=
  tensorModel_universalR k H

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
