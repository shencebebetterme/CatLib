/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:05:37 +08:00
-/
module

public import CatLib.HopfAlgebra.SemisimpleFinite
public import CatLib.HopfAlgebra.FiniteAntipode

/-! # The first two Hochschild equations for lifting a coproduct

For the normalized left integral t, the separability tensor has legs
t₁ and S(t₂). Contracting it with a cocycle solves the additive correction
equation in degree two and implements every derivation by a commutator.
No commutativity or characteristic hypothesis is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open HopfAlgebra Module Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k H B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    {t : H} (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    {ι : Type*} (r : Coalgebra.Repr k t ι) (ρ : H →ₐ[k] B)

omit [IsSemisimpleRing H] in
include ht in
/-- Move a multiplier across the two legs of the separability tensor
before applying a linear map on the second leg. -/
theorem move_multiplier (g : H →ₗ[k] B) (x : H) :
    ρ x * (∑ i ∈ r.index, ρ (r.left i) * g (antipode k (r.right i))) =
      ∑ i ∈ r.index, ρ (r.left i) * g (antipode k (r.right i) * x) := by
  obtain ⟨x,rfl⟩ := (finite_antipode_bijective k H).surjective x
  let F := LinearMap.mul' k B ∘ₗ TensorProduct.map ρ.toLinearMap (g ∘ₗ antipode k)
  have eq := integral_comul_slide ht x
  rw [← r.eq, Finset.mul_sum, Finset.mul_sum] at eq
  have h := congrArg F eq
  simpa only [F, map_sum, LinearMap.comp_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    map_mul, antipode_mul_antidistrib, Finset.mul_sum, mul_assoc] using h

omit [IsSemisimpleRing H] [FiniteDimensional k H] in
theorem normalized_contraction (norm : Bialgebra.counitAlgHom k H t = 1) (b : B) :
    ∑ i ∈ r.index, ρ (r.left i) * (ρ (antipode k (r.right i)) * b) = b := by
  have h := sum_mul_antipode_eq_algebraMap_counit r
  rw [show counit (R := k) t = 1 from norm, map_one] at h
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h, map_one, one_mul]

/-- An infinitesimal difference of algebra maps is inner. -/
theorem derivation_inner (u : H →ₗ[k] B)
    (der : ∀ x y, u (x * y) = ρ x * u y + u x * ρ y) :
    ∃ a : B, ∀ x, u x = a * ρ x - ρ x * a := by
  obtain ⟨t,h,n⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  let s := ℛ k t
  refine ⟨-(∑ i ∈ s.index, ρ (s.left i) * u (antipode k (s.right i))), fun x => ?_⟩
  rw [neg_mul, mul_neg, move_multiplier h s ρ u x]
  simp only [der, mul_add, Finset.sum_add_distrib]
  rw [normalized_contraction s ρ n]
  simp only [← mul_assoc, ← Finset.sum_mul]
  abel

/-- Every two-cocycle with values in the algebra bimodule induced by
ρ is a coboundary. The primitive corrects the multiplicativity defect. -/
theorem cocycle_boundary (u : H →ₗ[k] H →ₗ[k] B)
    (closed : ∀ x y z, u (x*y) z = ρ x * u y z + u x (y*z) - u x y * ρ z) :
    ∃ v : H →ₗ[k] B, ∀ x y, u x y = ρ x * v y - v (x*y) + v x * ρ y := by
  obtain ⟨t,h,n⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  let s := ℛ k t
  let v : H →ₗ[k] B := ∑ i ∈ s.index,
    LinearMap.mulLeft k (ρ (s.left i)) ∘ₗ u (antipode k (s.right i))
  have ev (x : H) : v x = ∑ i ∈ s.index, ρ (s.left i) * u (antipode k (s.right i)) x := by
    simp only [v, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  refine ⟨v, fun x y => ?_⟩
  have eq := move_multiplier h s ρ (u.flip y) x
  simp only [LinearMap.flip_apply, closed, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at eq
  rw [normalized_contraction s ρ n] at eq
  simp only [← mul_assoc, ← Finset.sum_mul] at eq
  rw [ev, ev, ev, eq]
  abel

end CatLib.HopfLifting
