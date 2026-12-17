/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:52:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.SmashCoproduct
public import CatLib.HopfAlgebra.Radford.Antipode
public import CatLib.TensorCategory.Reconstruction.SmallBialgebra
public import Mathlib.Algebra.Algebra.TransferInstance

/-! # The normal form as a Hopf algebra (EGNO 8.25.3)

The vector space is the ordinary tensor product of coinvariants and K. Its algebra
and coalgebra are transported via normal multiplication. The pure tensor identities
below identify both transported laws with the smash product and smash coproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra
open scoped TensorProduct

variable {k A K : Type*} [Field k] [Ring A] [Bialgebra k A]
    [Ring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)

/-- The Radford biproduct in tensor normal form for the given split projection. -/
def Bosonization (_split : ∀ h : K, π (i h) = h) := (projection i π).range ⊗[k] K

variable (split : ∀ h : K, π (i h) = h)
local notation "B" => LinearMap.range (projection i π)
local notation "S" => Bosonization i π split

instance : Ring S := fast_instance% (normalEquiv i π split).toEquiv.ring
instance : Algebra k S := fast_instance% (normalEquiv i π split).toEquiv.algebra k

/-- Multiplication in the ambient algebra identifies the tensor normal form as an algebra. -/
def bosonizationAlgEquiv : S ≃ₐ[k] A := (normalEquiv i π split).toEquiv.algEquiv k

instance : Bialgebra k S := transportBialgebra (bosonizationAlgEquiv i π split)

/-- Multiplication gives the isomorphism of bialgebras in the projection theorem. -/
def bosonizationEquiv : S ≃ₐc[k] A := transportBialgEquiv (bosonizationAlgEquiv i π split)

/-- The transported additive and scalar structures on the biproduct are those
of the usual tensor product. -/
def bosonizationLinearEquiv : B ⊗[k] K ≃ₗ[k] S :=
  (normalEquiv i π split).trans (bosonizationEquiv i π split).toLinearEquiv.symm

/-- A pure tensor in the normal form Hopf algebra. -/
def pure (b : B) (h : K) : S := bosonizationLinearEquiv i π split (b ⊗ₜ[k] h)

@[simp] theorem bosonizationEquiv_pure (b : B) (h : K) :
    bosonizationEquiv i π split (pure i π split b h) = b.val * i h := by
  change (bosonizationEquiv i π split).toLinearEquiv
    ((bosonizationEquiv i π split).toLinearEquiv.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The multiplication under the comparison has precisely the smash product law. -/
theorem bosonization_mul (b c : B) (h l : K) {ι : Type*} (r : Repr k h ι) :
    bosonizationEquiv i π split (pure i π split b h * pure i π split c l) =
      ∑ j ∈ r.index, (b.val * (action i π split (r.left j) c).val) * i (r.right j * l) := by
  rw [map_mul, bosonizationEquiv_pure, bosonizationEquiv_pure]
  exact normalForm_mul i π split b c h l r

/-- The coproduct under the comparison has precisely the smash coproduct law. -/
theorem bosonization_comul (b : B) (h : K) :
    TensorProduct.map (bosonizationEquiv i π split).toLinearMap (bosonizationEquiv i π split).toLinearMap
      (comul (R := k) (pure i π split b h)) = insertCoefficient i π
        ((projectedCoaction i π).lTensor B (projectedComul i π b.val)) *
          TensorProduct.map i.toLinearMap i.toLinearMap (comul h) := by
  exact (CoalgHomClass.map_comp_comul_apply (bosonizationEquiv i π split) _).trans
    (by rw [bosonizationEquiv_pure]; exact normalForm_comul i π split b h)

section Hopf
variable {A' : Type*} [Ring A'] [HopfAlgebra k A'] (i' : K →ₐc[k] A') (π' : A' →ₐc[k] K)
    (split' : ∀ h : K, π' (i' h) = h)

instance : HopfAlgebra k (Bosonization i' π' split') :=
  transportHopfAlgebra (bosonizationEquiv i' π' split')

/-- The comparison identifies the two antipodes whenever the ambient algebra is Hopf. -/
theorem bosonization_antipode (a : Bosonization i' π' split') :
    antipode k (bosonizationEquiv i' π' split' a) =
      bosonizationEquiv i' π' split' (antipode k a) :=
  antipode_bialgEquiv _ _

end Hopf
end CatLib.RadfordBiproduct

