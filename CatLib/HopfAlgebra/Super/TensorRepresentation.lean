/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:24:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.Representation
public import CatLib.HopfAlgebra.ComoduleTensor.Coaction

/-! # Tensor products under the change to super coordinates

The sign for interchanging a coefficient with the second vector is
cancelled by left translation on the second coefficient. Thus tensor
products of comodules with prescribed parity use the same underlying
coaction as before the change of multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib
open TensorProduct WithConv Super finiteRational
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k V W : Type*} [Field k] [NeZero (2 : k)]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Super tensor coaction on a pair of coaction values. The degree of
the first coefficient controls the sign on the second vector. -/
def HopfSuperalgebra.combine {H : Type*} [AddCommGroup H] [Module k H] [Coalgebra k H]
    (G : HopfSuperalgebra k H) (p : Module.End k W) :
    V ⊗[k] H →ₗ[k] W ⊗[k] H →ₗ[k] (V ⊗[k] W) ⊗[k] H :=
  twist (G.parity.lTensor V) (p.rTensor H) (TensorProduct.map₂ (TensorProduct.mk k V W) G.mul)

namespace ParityCharacter
variable {H : Type*} [Ring H] [HopfAlgebra k H] (z : ParityCharacter k H)

theorem combine_tmul {i : Bool} (x : V) {a : H} (ha : HasDegree z.parity.toLinearMap i a)
    (p : Module.End k W) (y : W) (b : H) :
    z.superalgebra.combine p (x ⊗ₜ[k] a) (y ⊗ₜ[k] b) =
      (x ⊗ₜ[k] power p i y) ⊗ₜ[k] (a * power z.left.toLinearMap i b) := by
  have ha' : HasDegree (z.superalgebra.parity.lTensor V) i (x ⊗ₜ[k] a) := by
    change HasDegree (z.parity.toLinearMap.lTensor V) i _
    rw [HasDegree,LinearMap.lTensor_tmul,show z.parity.toLinearMap a = _ from ha]
    cases i <;> simp [BoolSign.oriented,tmul_neg]
  have e : power (p.rTensor H) i (y ⊗ₜ[k] b) = power p i y ⊗ₜ[k] b := by
    cases i <;> simp [power]
  rw [HopfSuperalgebra.combine,twist_apply ha',e,TensorProduct.map₂_apply_tmul,
    TensorProduct.map_tmul,← z.superMul_of_degree ha]
  rfl

theorem combine_eq (p : Module.End k W) (u : V ⊗[k] H) (v : W ⊗[k] H)
    (hv : TensorProduct.map p z.left.toLinearMap v = v) :
    z.superalgebra.combine p u v = RightCoaction.combine u v := by
  induction u using TensorProduct.inductionOn with
  | add a b i j => simp only [map_add,LinearMap.add_apply,i,j]
  | tmul x a =>
    induction a using degree_induction (p := z.parity.toLinearMap) z.parity_parity with
    | add a b i j => simp only [tmul_add,map_add,LinearMap.add_apply,i,j]
    | homogeneous i a ha =>
      have eq (w : W ⊗[k] H) : z.superalgebra.combine p (x ⊗ₜ[k] a) w =
          RightCoaction.combine (x ⊗ₜ[k] a)
            (power (TensorProduct.map p z.left.toLinearMap) i w) := by
        induction w using TensorProduct.inductionOn with
        | add a b l m => simp only [map_add,l,m]
        | tmul y b =>
          rw [z.combine_tmul x ha]
          cases i <;> simp [power]
      rw [eq]
      cases i <;> simp [power,hv]

end ParityCharacter
end CatLib
