/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:34:49 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.CompatibleConvolution

/-!
# Yetter–Drinfeld compatibility (EGNO 7.15.2)

We use left actions and left coactions. As corrected in the errata to
page 166, the tensor action uses the ordinary coproduct. The equivalent
form of (7.48) without an antipode is the colinearity condition for the
half-braiding. Neither the coaction axioms nor a dimension bound are needed
for this equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open Coalgebra HopfAlgebra WithConv
open scoped TensorProduct

universe u
variable (k : Type*) (K : Type u) [Field k] [Ring K] [HopfAlgebra k K]
    {V : Type*} [AddCommGroup V] [Module k V]
    (δ : V →ₗ[k] K ⊗[k] V) (ρ : K →ₐ[k] Module.End k V)

/-- EGNO (7.48), in arbitrary finite expansions of `(Δ ⊗ id) Δ(a)`.
In Sweedler notation, `δ(a • z) = ∑ a₁ z₋₁ S(a₃) ⊗ a₂ • z₀`. -/
def Compatible : Prop :=
  ∀ (a : K) (z : V) {ι : Type u} {κ : ι → Type u} (r : Coalgebra.Repr k a ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)),
    δ (ρ a z) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, TensorProduct.map
        (LinearMap.mulLeft k ((s i).left j) ∘ₗ LinearMap.mulRight k (antipode k (r.right i)))
        (ρ ((s i).right j)) (δ z)

/-- Coact after letting the first factor act, then multiply on the right by the second. -/
def lhsTensor (z : V) : K ⊗[k] K →ₗ[k] K ⊗[k] V :=
  TensorProduct.lift (rightMul k K V).flip ∘ₗ
    TensorProduct.map (δ ∘ₗ (LinearMap.applyₗ (R := k) z).comp ρ.toLinearMap) LinearMap.id

/-- Act on the coaction by the two factors, in their original order. -/
def rhsTensor (z : V) : K ⊗[k] K →ₗ[k] K ⊗[k] V :=
  (TensorProduct.map₂ (LinearMap.mul k K) ρ.toLinearMap).flip (δ z)

@[simp] theorem lhsTensor_tmul (z : V) (a b : K) :
    lhsTensor k K δ ρ z (a ⊗ₜ[k] b) =
      TensorProduct.map (LinearMap.mulRight k b) LinearMap.id (δ (ρ a z)) := rfl

@[simp] theorem rhsTensor_tmul (z : V) (a b : K) :
    rhsTensor k K δ ρ z (a ⊗ₜ[k] b) =
      TensorProduct.map (LinearMap.mulLeft k a) (ρ b) (δ z) := rfl

/-- The map `a ↦ ∑ (a₁ • z)₋₁ a₂ ⊗ (a₁ • z)₀`. -/
def lhs (z : V) : K →ₗ[k] K ⊗[k] V := lhsTensor k K δ ρ z ∘ₗ comul

/-- The map `a ↦ ∑ a₁ z₋₁ ⊗ a₂ • z₀`. -/
def rhs (z : V) : K →ₗ[k] K ⊗[k] V := rhsTensor k K δ ρ z ∘ₗ comul

variable {ι : Type*} {κ : ι → Type*}

theorem lhs_apply (z : V) (a : K) (r : Coalgebra.Repr k a ι) :
    lhs k K δ ρ z a = ∑ i ∈ r.index,
      TensorProduct.map (LinearMap.mulRight k (r.right i)) LinearMap.id (δ (ρ (r.left i) z)) := by
  simp only [lhs, LinearMap.comp_apply, ← r.eq, map_sum, lhsTensor_tmul]

theorem rhs_apply (z : V) (a : K) (r : Coalgebra.Repr k a ι) :
    rhs k K δ ρ z a = ∑ i ∈ r.index,
      TensorProduct.map (LinearMap.mulLeft k (r.left i)) (ρ (r.right i)) (δ z) := by
  simp only [rhs, LinearMap.comp_apply, ← r.eq, map_sum, rhsTensor_tmul]

/-- Expanding the diagonal action followed by right convolution with the antipode
gives exactly the right-hand side of (7.48). -/
theorem rhs_antipode_apply (z : V) (a : K) (r : Coalgebra.Repr k a ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    rightConv k K (rhs k K δ ρ z) (toConv (antipode k)) a =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, TensorProduct.map
        (LinearMap.mulLeft k ((s i).left j) ∘ₗ LinearMap.mulRight k (antipode k (r.right i)))
        (ρ ((s i).right j)) (δ z) := by
  rw [rightConv_apply k K _ _ a r]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rhs_apply k K δ ρ z _ (s i), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize δ z = w
  induction w using TensorProduct.inductionOn with
  | tmul x v => simp [rightMul_apply, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The antipode cancels the extra factor on the left of the colinearity equation. -/
theorem lhs_antipode_apply (z : V) (a : K) :
    rightConv k K (lhs k K δ ρ z) (toConv (antipode k)) a = δ (ρ a z) := by
  let F := δ ∘ₗ (LinearMap.applyₗ (R := k) z).comp ρ.toLinearMap
  have e : lhs k K δ ρ z = rightConv k K F (toConv LinearMap.id) := rfl
  rw [e, rightConv_mul, LinearMap.id_mul_antipode, rightConv_one]
  rfl

/-- The antipode-free form of Yetter–Drinfeld compatibility. The two
implications use the two convolution inverse identities of the antipode. -/
@[simp] theorem compatible_iff :
    Compatible k K δ ρ ↔ ∀ z, lhs k K δ ρ z = rhs k K δ ρ z := by
  let F := fun z : V => δ ∘ₗ (LinearMap.applyₗ (R := k) z).comp ρ.toLinearMap
  have e (z : V) : lhs k K δ ρ z = rightConv k K (F z) (toConv LinearMap.id) := rfl
  constructor
  · intro h z
    have hz : F z = rightConv k K (rhs k K δ ρ z) (toConv (antipode k)) := by
      apply LinearMap.ext
      intro a
      let r := ℛ k a
      let s := fun i => ℛ k (r.left i)
      rw [rhs_antipode_apply k K δ ρ z a r s]
      exact h a z r s
    rw [e, hz, rightConv_mul, LinearMap.antipode_mul_id, rightConv_one]
  · intro h a z ι κ r s
    rw [← rhs_antipode_apply k K δ ρ z a r s, ← h z, lhs_antipode_apply]

/-- The same identity with arbitrary index universes for the finite sums. -/
theorem Compatible.apply (h : Compatible k K δ ρ) (a : K) (z : V)
    (r : Coalgebra.Repr k a ι) (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    δ (ρ a z) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, TensorProduct.map
        (LinearMap.mulLeft k ((s i).left j) ∘ₗ LinearMap.mulRight k (antipode k (r.right i)))
        (ρ ((s i).right j)) (δ z) := by
  rw [← rhs_antipode_apply k K δ ρ z a r s, ← (compatible_iff k K δ ρ).mp h z,
    lhs_antipode_apply]

end CatLib.YetterDrinfeld
