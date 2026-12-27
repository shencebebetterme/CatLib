/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:23:42 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.DualMap
public import CatLib.HopfAlgebra.QuantumDouble.Yetter

/-! # The Drinfeld double cross relation (EGNO 7.14.5)

The two outer legs of the iterated coproduct of h act on f by
x ↦ f(h₃ x S⁻¹(h₁)). This is (7.46) evaluated on x, with the **opposite**
coproduct on the dual. Contract the Yetter–Drinfeld equation with f ∘ S⁻¹.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)

/-- The inverse of the transposed antipode is the transpose of the inverse. -/
theorem dualCopAntipode_apply (φ : D) (x : H) :
    (dualCopAntipode k H φ).ofConv x = φ.ofConv (S⁻ x) := by
  obtain ⟨y, rfl⟩ := (finite_antipode_bijective k H).2 x
  rw [dualCopAntipode_apply_antipode, HasBijectiveAntipode.inverse_antipode]

/-- The functional left after pairing the outer legs of Δ²(f) with S⁻¹(a) and c. -/
def translateDual (φ : D) (a c : H) : D :=
  toConv (φ.ofConv ∘ₗ LinearMap.mulRight k (S⁻ a) ∘ₗ LinearMap.mulLeft k c)

@[simp] theorem translateDual_apply (φ : D) (a c x : H) :
    (translateDual k H φ a c).ofConv x = φ.ofConv (c * x * S⁻ a) := rfl

/-- The antipode appearing in the coaction identity cancels after contraction. -/
theorem translateDual_antipode (φ : D) (a c x : H) :
    (dualCopAntipode k H φ).ofConv (a * (x * antipode k c)) =
      (dualCopAntipode k H (translateDual k H φ a c)).ofConv x := by
  rw [dualCopAntipode_apply, dualCopAntipode_apply, translateDual_apply,
    HasBijectiveAntipode.inverse_mul, HasBijectiveAntipode.inverse_mul,
    HasBijectiveAntipode.inverse_antipode]

variable (Z : Center (FiniteModuleRep k H))

private theorem contract_translate (φ : D) (a b c : H) (t : H ⊗[k] Z.1.V) :
    contract k H Z.1.V (dualCopAntipode k H φ).ofConv
      (TensorProduct.map (LinearMap.mulLeft k a ∘ₗ LinearMap.mulRight k (antipode k c))
        (Z.1.ρ b) t) =
    Z.1.ρ b (contract k H Z.1.V (dualCopAntipode k H (translateDual k H φ a c)).ofConv t) := by
  induction t with
  | tmul x z =>
    rw [TensorProduct.map_tmul, contract_tmul, contract_tmul, map_smul]
    exact congrArg (fun r : k => r • Z.1.ρ b z) (translateDual_antipode k H φ a c x)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Linear evaluation on a vector in a central representation. -/
def actOn (z : Z.1.V) : reconstructed k H →ₗ[k] Z.1.V where
  toFun a := (a.asHom.app Z).hom z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ι : Type*} {κ : ι → Type*}

/-- The relation holds for every finite choice of Sweedler expansions. -/
theorem cross_relation_repr (φ : D) (a : H) (r : Coalgebra.Repr k a ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    ofDual k H φ * ofAlgebra k H a = ordered k H
      (∑ i ∈ r.index, ∑ j ∈ (s i).index, (s i).right j ⊗ₜ[k]
        translateDual k H φ ((s i).left j) (r.right i)) := by
  apply action_ext
  intro W z
  change contract k H W.1.V (dualCopAntipode k H φ).ofConv (coaction k H W (W.1.ρ a z)) =
    actOn k H W z (ordered k H _)
  rw [coaction_action k H W a z r s]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact contract_translate k H W φ ((s i).left j) ((s i).right j) (r.right i) _

/-- The right side of (7.46), in H-first order. -/
def cross (φ : D) (a : H) : H ⊗[k] D :=
  ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
    (ℛ k ((ℛ k a).left i)).right j ⊗ₜ[k]
      translateDual k H φ ((ℛ k ((ℛ k a).left i)).left j) ((ℛ k a).right i)

theorem cross_relation (φ : D) (a : H) :
    ofDual k H φ * ofAlgebra k H a = ordered k H (cross k H φ a) :=
  cross_relation_repr k H φ a (ℛ k a) fun i => ℛ k ((ℛ k a).left i)

end CatLib.QuantumDouble
