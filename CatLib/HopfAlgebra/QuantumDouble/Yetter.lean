/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:20:40 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.GammaCoaction

/-! # Yetter–Drinfeld compatibility for the center of the representation category

The linearity of the half-braiding over the Hopf algebra translates into
the compatibility of the action and coaction. We use arbitrary Sweedler
expansions so that contraction gives the cross relation of EGNO (7.46)
without any choice of basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory MonoidalCategory FiniteModuleRep Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (Z : Center (FiniteModuleRep k H)) {ι : Type*} {κ : ι → Type*}
local notation "L" => regular k H

/-- The antipode cancels the diagonal action on the regular tensor factor.
In Sweedler notation, `∑ a₁ • (x ⊗ S(a₂)) = (a • x) ⊗ 1`. -/
theorem sum_action_antipode (X : FiniteModuleRep k H) (a : H) (x : X.V)
    (r : Coalgebra.Repr k a ι) :
    ∑ i ∈ r.index, (tensor X L).ρ (r.left i) (x ⊗ₜ[k] antipode k (A := H) (r.right i)) =
      X.ρ a x ⊗ₜ[k] (1 : H) := by
  let s := fun i => ℛ k (r.left i)
  let t := fun i => ℛ k (r.right i)
  let m := LinearMap.mul' k H ∘ₗ (antipode k (A := H)).lTensor H
  have e := congrArg (TensorProduct.map (X.eval x) m) (sum_tmul_tmul_eq r s t)
  simp only [map_sum, TensorProduct.map_tmul] at e
  refine Eq.trans ?_ (e.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_ρ_apply_tmul, ← (s i).eq, map_sum]
    exact Finset.sum_congr rfl fun j _ => rfl
  · have h := congrArg (TensorProduct.map (X.eval x) (Algebra.linearMap k H))
      (sum_tmul_counit_eq r)
    simp only [map_sum, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.tmul_sum]
    exact congrArg (fun y => X.eval x (r.left i) ⊗ₜ[k] y)
      (sum_mul_antipode_eq_algebraMap_counit (t i))

/-- Equivariance of the regular half-braiding gives the compatibility
before expanding the tensor product action on the target. -/
theorem coaction_action_single (a : H) (z : Z.1.V) (r : Coalgebra.Repr k a ι) :
    coaction k H Z (Z.1.ρ a z) =
      ∑ i ∈ r.index, (tensor L Z.1).ρ (r.left i)
        (TensorProduct.map (LinearMap.mulRight k (antipode k (r.right i))) LinearMap.id
          (coaction k H Z z)) := by
  rw [coaction_apply, ← sum_action_antipode k H Z.1 a z r, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((Z.2.β L).hom.comm (r.left i) (z ⊗ₜ[k] antipode k (A := H) (r.right i))).trans
    (congrArg ((tensor L Z.1).ρ (r.left i)) (beta_regular_apply k H Z z _))

/-- Expand the action on the regular tensor factor after right translation. -/
private theorem tensor_translate (X : FiniteModuleRep k H) (a b : H)
    (r : Coalgebra.Repr k a ι) (w : H ⊗[k] X.V) :
    (tensor L X).ρ a (TensorProduct.map (LinearMap.mulRight k b) LinearMap.id w) =
      ∑ i ∈ r.index, TensorProduct.map
        (LinearMap.mulLeft k (r.left i) ∘ₗ LinearMap.mulRight k b) (X.ρ (r.right i)) w := by
  induction w using TensorProduct.inductionOn with
  | tmul h x =>
    rw [TensorProduct.map_tmul, tensor_ρ_apply_tmul, ← r.eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  | add v w hv hw =>
    simp only [map_add, hv, hw, Finset.sum_add_distrib]

/-- The left-left Yetter–Drinfeld identity for a central representation.
For `δ(z) = ∑ z₋₁ ⊗ z₀` it reads
`δ(a • z) = ∑ a₁ z₋₁ S(a₃) ⊗ a₂ • z₀`. -/
theorem coaction_action (a : H) (z : Z.1.V) (r : Coalgebra.Repr k a ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    coaction k H Z (Z.1.ρ a z) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, TensorProduct.map
        (LinearMap.mulLeft k ((s i).left j) ∘ₗ LinearMap.mulRight k (antipode k (r.right i)))
        (Z.1.ρ ((s i).right j)) (coaction k H Z z) := by
  rw [coaction_action_single k H Z a z r]
  exact Finset.sum_congr rfl fun i _ =>
    tensor_translate k H Z.1 (r.left i) (antipode k (r.right i)) (s i) (coaction k H Z z)

end CatLib.QuantumDouble
