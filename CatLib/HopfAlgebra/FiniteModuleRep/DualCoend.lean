/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:27:30 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.HopfAlgebra.CoendCongr
public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery
public import CatLib.TensorCategory.CoendReconstruction.Antipode
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal

/-! # The matrix coefficient coend of finite representations is the Hopf dual -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.DualCoend
open CategoryTheory Limits MonoidalCategory MatrixCoefficient Module QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "U" => forget k H
local notation "D" => WithConv (Dual k H)
attribute [local instance] dualHopfAlgebra
variable [HasCoend (bifunctor (forget k H))]
local notation "Q" => Coend (U)
local instance fin (X : FiniteModuleRep k H) : FiniteDimensional k ((U).obj X) :=
  inferInstanceAs (FiniteDimensional k X.V)

def pairing : H ≃ₗ[k] Dual k Q :=
  (endAlgEquivOfLarge k H).toLinearEquiv.trans (endEquivDual (U))

theorem finite : FiniteDimensional k Q := by
  let : FiniteDimensional k (Dual k Q) := Module.Finite.equiv (pairing k H)
  exact Module.Finite.of_injective (Module.Dual.eval k Q) ((Free.chooseBasis k Q).eval_injective)

attribute [local instance] finite

def linear : Q ≃ₗ[k] D :=
  ((Module.evalEquiv k Q).trans (pairing k H).dualMap).trans (WithConv.linearEquiv k (Dual k H)).symm

theorem linear_coeff (X : FiniteModuleRep k H) (φ : Dual k X.V) (x : X.V) (a : H) :
    (linear k H (coeff (U) X φ x)).ofConv a = φ (X.ρ a x) := by
  change evaluate (U) (endAlgEquivOfLarge k H a) (coeff (U) X φ x) = _
  rw [evaluate_coeff]
  exact congrArg φ (endAlgEquivOfLarge_apply k H a X x)

theorem linear_product (X Y : FiniteModuleRep k H)
    (φ : Dual k X.V) (ψ : Dual k Y.V) (x : X.V) (y : Y.V) :
    linear k H (coeff (U) X φ x * coeff (U) Y ψ y) =
      linear k H (coeff (U) X φ x) * linear k H (coeff (U) Y ψ y) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  rw [coeff_mul_coeff,linear_coeff,← QuantumDouble.pair_comul]
  change tensorForm (U) X Y φ ψ ((tensor X Y).ρ a (x ⊗ₜ[k] y)) = _
  rw [tensor_ρ_apply_tmul]
  generalize Coalgebra.comul (R:=k) a = t
  induction t with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul, FiniteDual.pair_tmul,linear_coeff,linear_coeff]
    exact tensorForm_apply (U) X Y φ ψ (X.ρ a x) (Y.ρ b y)

theorem linear_mul (x y : Q) : linear k H (x*y) = linear k H x * linear k H y := by
  induction x using coeff_induction (U) with
  | zero => simp
  | add _ _ a b => simp only [add_mul,map_add,a,b]
  | pure X φ x =>
    induction y using coeff_induction (U) with
    | zero => simp
    | add _ _ a b => simp only [mul_add,map_add,a,b]
    | pure Y ψ y => exact linear_product k H X Y φ ψ x y

local notation "E" => endAlgEquivOfLarge k H

theorem at_element (z : Q) (x : H) :
    (linear k H z).ofConv x = evaluate (U) ((E) x) z := rfl

theorem pairing_map (z : Q ⊗[k] Q) (x y : H) :
    dualPair k H (TensorProduct.map (linear k H).toLinearMap (linear k H).toLinearMap z)
      (x ⊗ₜ[k] y) = FiniteDual.pair (evaluate (U) ((E) x)) (evaluate (U) ((E) y)) z := by
  induction z with
  | tmul a b => rw [TensorProduct.map_tmul,dualPair_tmul,FiniteDual.pair_tmul]; rfl
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]

/-- The coefficient at v and φ is the functional a ↦ φ(av). -/
def equivalence : Q ≃ₐc[k] D where
  toCoalgEquiv := {
    toLinearEquiv := linear k H
    counit_comp := by
      refine LinearMap.ext fun z => ?_
      change (linear k H z).ofConv 1 = evaluate (U) 1 z
      rw [at_element,map_one]
    map_comp_comul := by
      refine LinearMap.ext fun z => ?_
      change TensorProduct.map (linear k H).toLinearMap (linear k H).toLinearMap (comul (U) z) =
        Coalgebra.comul (R:=k) (linear k H z)
      apply (dualPair k H).injective
      refine TensorProduct.ext' fun x y => ?_
      rw [pairing_map,dual_comul,dualComul_apply,at_element,map_mul,MatrixCoefficient.pair_comul] }
  map_mul' := linear_mul k H

/-- A bialgebra isomorphism still preserves both structures after reversing
both coproducts. The underlying linear map stays the same. -/
def coopposite {A B : Type u} [Ring A] [Ring B] [Bialgebra k A] [Bialgebra k B]
    (e : A ≃ₐc[k] B) : Coopposite A ≃ₐc[k] Coopposite B := by
  let t : Coopposite A ≃ₐ[k] Coopposite B := e.toAlgEquiv
  refine BialgEquiv.ofAlgEquiv t (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_)
  · exact CoalgHomClass.counit_comp_apply e (Coopposite.uncoop x)
  change TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
    (TensorProduct.comm k A A (Coalgebra.comul (R:=k) (Coopposite.uncoop x))) =
      TensorProduct.comm k B B (Coalgebra.comul (R:=k) (e (Coopposite.uncoop x)))
  rw [TensorProduct.map_comm]
  exact congrArg (TensorProduct.comm k B B) (CoalgHomClass.map_comp_comul_apply e _)

end CatLib.FiniteModuleRep.DualCoend
