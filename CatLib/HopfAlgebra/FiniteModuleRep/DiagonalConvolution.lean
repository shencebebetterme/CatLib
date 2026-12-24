/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:26:29 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TensorConjugation
public import CatLib.HopfAlgebra.FiniteModuleRep.RestrictionExact

/-! # Separating the two copies of a Hopf algebra along the diagonal

The identities used in the induction adjunction are the two convolution
cancellations of the first tensor inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "r₀" => (Algebra.TensorProduct.includeRight : H →ₐ[k] B)
local notation "S" => antipode k (A := H)
local notation "l₁" => toConv (AlgHom.toLinearMap (l₀))
local notation "r₁" => toConv (AlgHom.toLinearMap (r₀))
local notation "s₁" => toConv (AlgHom.toLinearMap (l₀) ∘ₗ (S))
local notation "D" => toConv (comul (R := k) (A := H))

theorem diagonal_conv : D = l₁ * r₁ := by
  apply WithConv.ext
  change comul = LinearMap.mul' k _ ∘ₗ TensorProduct.map
    (l₀).toLinearMap (r₀).toLinearMap ∘ₗ comul
  have h : LinearMap.mul' k _ ∘ₗ TensorProduct.map
      (l₀).toLinearMap (r₀).toLinearMap = LinearMap.id := by
    ext a b
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [← LinearMap.comp_assoc, h, LinearMap.id_comp]

theorem strip_conv : s₁ * D = r₁ := by
  have e : s₁ * l₁ = 1 :=
    (map_mul (l₀).convPostcomp (toConv (S)) (toConv LinearMap.id)).symm.trans
      (by rw [LinearMap.antipode_mul_id, map_one])
  rw [diagonal_conv, ← mul_assoc, e, one_mul]

theorem antipode_conv :
    toConv (TensorProduct.map (S) (LinearMap.id : H →ₗ[k] H) ∘ₗ comul) = s₁ * r₁ := by
  apply WithConv.ext
  change _ = LinearMap.mul' k _ ∘ₗ TensorProduct.map
    ((l₀).toLinearMap ∘ₗ (S)) (r₀).toLinearMap ∘ₗ comul
  have h : LinearMap.mul' k _ ∘ₗ TensorProduct.map
      ((l₀).toLinearMap ∘ₗ (S)) (r₀).toLinearMap =
        TensorProduct.map (S) (LinearMap.id : H →ₗ[k] H) := by
    ext a b
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [← LinearMap.comp_assoc, h]

/-- Cancellation of the regular and right antipode actions on the generator. -/
theorem recover (b : H) {ι : Type*} (r : Repr k b ι) :
    ∑ i ∈ r.index, (r.left i ⊗ₜ[k] (1 : H)) *
      TensorProduct.map (S) LinearMap.id (comul (R := k) (r.right i)) = 1 ⊗ₜ[k] b := by
  let g := toConv (TensorProduct.map (S) (LinearMap.id : H →ₗ[k] H) ∘ₗ comul)
  have h : l₁ * g = r₁ := by
    unfold g
    rw [antipode_conv, ← mul_assoc, IsConjugation.conv_inverse, one_mul]
  exact (r.convMul_apply (l₁) g).symm.trans (congrArg (fun z : WithConv (H →ₗ[k] B) => z b) h)

theorem strip (b : H) {ι : Type*} (r : Repr k b ι) :
    ∑ i ∈ r.index, (antipode k (r.left i) ⊗ₜ[k] (1 : H)) * comul (R := k) (r.right i) =
      1 ⊗ₜ[k] b :=
  (r.convMul_apply (s₁) (D)).symm.trans
    (congrArg (fun z : WithConv (H →ₗ[k] B) => z b) (strip_conv k H))

end Diagonal

end CatLib.FiniteModuleRep
