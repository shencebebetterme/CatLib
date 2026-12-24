/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:37:36 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.DualRepresentation
public import CatLib.HopfAlgebra.ComoduleTensor.Monoidal
public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal

/-! # Tensor products of dual representations

The transposed multiplication on the dual acts on the tensor product
by contraction against the product coaction.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Category Limits MonoidalCategory
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open WithConv QuantumDouble finiteRational
attribute [local instance] dualHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "C" => FiniteRightComodule k H
local notation "E" => representationEquivalence k H

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Pair a functional with the coefficient of a vector. -/
def contraction : V ⊗[k] H →ₗ[k] (D) →ₗ[k] V where
  toFun t := {
    toFun f := contract V f.ofConv t
    map_add' f g := contract_add f.ofConv g.ofConv t
    map_smul' a f := contract_smul a f.ofConv t }
  map_add' s t := LinearMap.ext fun f => map_add (contract V f.ofConv) s t
  map_smul' a t := LinearMap.ext fun f => map_smul (contract V f.ofConv) a t

omit [FiniteDimensional k H] in
theorem contraction_tmul (x : V) (a : H) (f : D) :
    contraction k H (x ⊗ₜ[k] a) f = f.ofConv a • x := contract_tmul V f.ofConv x a

theorem contraction_pair (t : (D) ⊗[k] (D)) (x : V) (a : H) (y : W) (b : H) :
    TensorProduct.map (contraction k H (x ⊗ₜ[k] a)) (contraction k H (y ⊗ₜ[k] b)) t =
      dualPair k H t (a ⊗ₜ[k] b) • (x ⊗ₜ[k] y) := by
  induction t with
  | tmul f g =>
    rw [TensorProduct.map_tmul, contraction_tmul, contraction_tmul,
      dualPair_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul,
      smul_comm (f.ofConv a) (g.ofConv b) x, TensorProduct.smul_tmul']
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_smul, hs, ht]

theorem contraction_combine (s : V ⊗[k] H) (t : W ⊗[k] H) (f : D) :
    TensorProduct.map (contraction k H s) (contraction k H t) (Coalgebra.comul (R := k) f) =
      contract (V ⊗[k] W) f.ofConv (RightCoaction.combine s t) := by
  induction s with
  | tmul x a =>
    induction t with
    | tmul y b =>
      rw [contraction_pair, dual_comul, dualComul_apply, RightCoaction.combine_tmul,
        contract_tmul]
    | add t u ht hu =>
      rw [map_add, map_add, TensorProduct.map_add_right, LinearMap.add_apply, ht, hu, map_add]
  | add s u hs hu =>
    rw [map_add, map_add, TensorProduct.map_add_left, LinearMap.add_apply, LinearMap.add_apply,
      hs, hu, map_add]

variable (X Y : FiniteRightComodule k H)

/-- The orbit map is dual evaluation on the coaction. -/
theorem eval_eq (x : X.obj) :
    ((E).functor.obj X).eval x = contraction k H (X.coaction.coact x) :=
  LinearMap.ext fun f => dual_action k H X f x

theorem action_tensor (x : X.obj) (y : Y.obj) (f : D) :
    (FiniteModuleRep.tensor ((E).functor.obj X) ((E).functor.obj Y)).ρ f (x ⊗ₜ[k] y) =
      contract (X.obj ⊗[k] Y.obj) f.ofConv
        (RightCoaction.combine (X.coaction.coact x) (Y.coaction.coact y)) := by
  rw [FiniteModuleRep.tensor_ρ_apply_tmul, eval_eq, eval_eq]
  exact contraction_combine k H _ _ f

end CatLib.FiniteRightComodule
