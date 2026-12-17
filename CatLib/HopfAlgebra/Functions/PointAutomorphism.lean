/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:40:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.TensorPoints

/-! # Automorphisms of finite function Hopf algebras and their groups of points -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [CommGroup G] [Finite G]
local notation "H" => G → k

omit [CommGroup G] [Finite G] in
theorem eval₂_map (f : H →ₗ[k] H) (σ : G → G) (hf : ∀ a x, f a x = a (σ x))
    (t : (G → k) ⊗[k] (G → k)) (x y : G) :
    eval₂ k x y (TensorProduct.map f f t) = eval₂ k (σ x) (σ y) t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [map_tmul, eval₂_tmul, eval₂_tmul, hf, hf]
  | add _ _ ha hb => simp only [map_add, ha, hb]

/-- Pull back functions by an automorphism of the group. -/
def pullbackAut (k : Type*) [Field k] (σ : G ≃* G) : (G → k) ≃ₐc[k] (G → k) := by
  let e := AlgEquiv.piCongrLeft' k (fun _ : G => k) σ.toEquiv.symm
  refine BialgEquiv.ofAlgEquiv e (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
  · change a (σ 1) = a 1
    rw [map_one]
  · change TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (R := k) a) =
      Coalgebra.comul (e a)
    apply eval₂_ext
    intro x y
    rw [eval₂_map e.toLinearMap σ (fun _ _ => rfl)]
    exact (comul_apply a (σ x) (σ y)).trans
      ((congrArg a (map_mul σ x y)).symm.trans (comul_apply (e a) x y).symm)

@[simp] theorem pullbackAut_apply (σ : G ≃* G) (a : H) (x : G) :
    pullbackAut k σ a x = a (σ x) := rfl

/-- Conversely, recover the permutation of the points using their characters. -/
def pointAut (e : H ≃ₐc[k] H) : G ≃* G :=
  (recover e).trans (pointEquiv k G).symm

theorem pointAut_apply (e : H ≃ₐc[k] H) (a : H) (x : G) :
    e a x = a (pointAut e x) := by
  have h : pointEquiv k G (pointAut e x) = recover e x :=
    (pointEquiv k G).apply_symm_apply _
  exact congrArg (fun f => f a) h.symm

end CatLib.FiniteFunctions
