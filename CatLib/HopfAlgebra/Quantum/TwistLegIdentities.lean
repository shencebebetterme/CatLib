/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:34:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistLegs
public import CatLib.HopfAlgebra.Quantum.QuantumGroup

/-! # The cocycle and crossing identities in three tensor legs -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLeg
open TensorProduct
variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "α" => Algebra.TensorProduct.assoc k k k H H H

theorem swapFirst_assoc_pair (z : T₂) (b : H) :
    swapFirst ((α) (z ⊗ₜ[k] b)) = (α) ((σ) z ⊗ₜ[k] b) := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

theorem firstTwo_deltaFirst (δ : H →ₐ[k] (H ⊗[k] H))
    (r : H ⊗[k] H) (hr : ∀ x : H, r * δ x = (Algebra.TensorProduct.comm k H H) (δ x) * r) (z : T₂) :
    firstTwo r * deltaFirst δ z = swapFirst (deltaFirst δ z) * firstTwo r := by
  induction z with
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b =>
    change firstTwo r * (α) (δ a ⊗ₜ[k] b) = swapFirst ((α) (δ a ⊗ₜ[k] b)) * firstTwo r
    rw [swapFirst_assoc_pair, ← assoc_pair_one, ← map_mul, ← map_mul]
    simp [Algebra.TensorProduct.tmul_mul_tmul, hr]

theorem lastTwo_deltaLast (δ : H →ₐ[k] (H ⊗[k] H))
    (r : H ⊗[k] H) (hr : ∀ x : H, r * δ x = (Algebra.TensorProduct.comm k H H) (δ x) * r) (z : T₂) :
    lastTwo r * deltaLast δ z = swapLast (deltaLast δ z) * lastTwo r := by
  induction z with
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b =>
    change ((1 : H) ⊗ₜ[k] r) * (a ⊗ₜ[k] δ b) = (a ⊗ₜ[k] (σ) (δ b)) * (1 ⊗ₜ[k] r)
    simp [Algebra.TensorProduct.tmul_mul_tmul, hr]

/-- The two ways of expanding a normalized twist agree in right-associated coordinates. -/
theorem cocycle_legs {H : Type*} [Ring H] [Bialgebra k H] {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J) :
    deltaFirst (Bialgebra.comulAlgHom k H) J.val * firstTwo J.val =
      deltaLast (Bialgebra.comulAlgHom k H) J.val * lastTwo J.val := by
  refine Eq.trans ?_ hJ.cocycle.symm
  rw [← assoc_pair_one]
  exact (map_mul (Algebra.TensorProduct.assoc k k k H H H) _ _).symm

/-- Both twisted hexagons use this cancellation, with different leg permutations. -/
theorem hexagon_cancel {G : Type*} [Group G] (l pre post r s u v w y opp p q t : G)
    (hpre : pre*l = opp*u) (hpost : post*l = p*v) (hs : s*p = q*s)
    (hm : q*w = t*y) (hr : r*t = opp*r) :
    l⁻¹ * (pre⁻¹ * (r*s) * post) * l = (u⁻¹*r*y) * (w⁻¹*s*v) := by
  have hq : q = t*y*w⁻¹ := by rw [← hm]; group
  calc
    _ = (pre*l)⁻¹ * r * (s * (post*l)) := by group
    _ = (opp*u)⁻¹ * r * ((q*s)*v) := by rw [hpre, hpost, ← mul_assoc s, hs]
    _ = u⁻¹ * opp⁻¹ * (r*t) * y * w⁻¹ * s * v := by rw [hq]; group
    _ = _ := by rw [hr]; group

end CatLib.TensorLeg
