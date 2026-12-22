/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:19:06 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Transpose
public import Mathlib.LinearAlgebra.Contraction

/-! # Tensor products of covectors for commutative bialgebras -/
@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u v
variable {k : Type u} [Field k] {A : Type v} [Ring A] [IsMulCommutative A]
variable [Bialgebra k A]

def covectorUnit (k : Type u) (A : Type v) [Field k] [Ring A] [IsMulCommutative A]
    [Bialgebra k A] : 𝟙_ (FiniteModuleRep k A) ≅ covectors (𝟙_ _) :=
  isoMk (LinearMap.ringLmapEquivSelf k k k).symm.toModuleIso (fun h r => by
    change k at r
    apply LinearMap.ext
    intro a
    change k at a
    change a * (Coalgebra.counit (R := k) h * r) = (Coalgebra.counit (R := k) h * a) * r
    rw [← mul_assoc,mul_comm a])

variable (X Y : FiniteModuleRep k A)

theorem tensor_pair (t : A ⊗[k] A) (p : Module.Dual k X.V) (q : Module.Dual k Y.V)
    (x : X.V) (y : Y.V) :
    TensorProduct.dualDistribEquiv k X.V Y.V
      ((covectors X).tensorAction (covectors Y) t (p ⊗ₜ[k] q)) (x ⊗ₜ[k] y) =
    TensorProduct.dualDistribEquiv k X.V Y.V (p ⊗ₜ[k] q)
      (X.tensorAction Y t (x ⊗ₜ[k] y)) := by
  induction t with
  | tmul h g =>
    rw [tensorAction_tmul,tensorAction_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul]
    rfl
  | add a b ha hb =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,
      LinearMap.add_apply,ha,hb]

def covectorTensor : covectors X ⊗ covectors Y ≅ covectors (X ⊗ Y) :=
  isoMk (TensorProduct.dualDistribEquiv k X.V Y.V).toModuleIso (fun h t => by
    change Module.Dual k X.V ⊗[k] Module.Dual k Y.V at t
    induction t with
    | tmul p q =>
      apply TensorProduct.ext'
      intro x y
      exact tensor_pair X Y (Coalgebra.comul (R := k) h) p q x y
    | add a b ha hb =>
      rw [map_add,map_add,map_add,map_add,ha,hb])

end CatLib.FiniteModuleRep