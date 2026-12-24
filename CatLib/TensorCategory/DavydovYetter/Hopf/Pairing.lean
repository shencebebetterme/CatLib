/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:35:47 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteComodule
public import Mathlib.LinearAlgebra.Contraction

/-! # Expansion of tensors in the first factor
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf

open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]

variable (N : Type*) [AddCommGroup N] [Module k N]

/-- Contract the first factor against a functional. -/
def pairing : H ⊗[k] N ≃ₗ[k] (Module.Dual k H →ₗ[k] N) :=
  TensorProduct.congr (Module.evalEquiv k H) (LinearEquiv.refl k N) ≪≫ₗ
    dualTensorHomEquiv k (Module.Dual k H) N

theorem pairing_apply (t : H ⊗[k] N) (p : Module.Dual k H) :
    pairing k H N t p = contractLeft N p t := by
  induction t with
  | tmul x y =>
    rw [pairing, LinearEquiv.trans_apply, TensorProduct.congr_tmul, dualTensorHomEquiv_tmul,
      contractLeft_tmul]
    rfl
  | add t u ht hu => rw [map_add, map_add, LinearMap.add_apply, ht, hu]

theorem pairing_symm (l : Module.Dual k H →ₗ[k] N) (p : Module.Dual k H) :
    contractLeft N p ((pairing k H N).symm l) = l p := by
  rw [← pairing_apply, LinearEquiv.apply_symm_apply]

theorem pairing_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (t : H ⊗[k] N) :
    t = ∑ i, b i ⊗ₜ[k] contractLeft N (b.coord i) t := by
  apply contractLeft_ext
  intro p
  simp only [map_sum, contractLeft_tmul]
  simp only [← pairing_apply]
  exact (congrArg (pairing k H N t) (b.sum_dual_apply_smul_coord p)).symm.trans
    (by rw [map_sum]; simp only [map_smul])

end CatLib.DavydovYetter.Hopf
