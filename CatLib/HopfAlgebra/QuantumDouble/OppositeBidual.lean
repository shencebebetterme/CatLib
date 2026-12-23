/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:21:32 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.HopfAlgebra.Opposite

/-! # The ordinary dual of the coopposite dual -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Module Coalgebra HopfAlgebra WithConv MulOpposite
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8192
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

local notation "D" => WithConv (Dual k H)
local notation "W" => WithConv (Dual k (D))
attribute [local instance] dualCopHopfAlgebra
local instance oppositeBidualFiniteD : FiniteDimensional k (D) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
local instance oppositeBidualHopfW : HopfAlgebra k (W) := dualHopfAlgebra k (D)
local instance oppositeBidualCoalW : Coalgebra k (W) := (oppositeBidualHopfW k H).toCoalgebra

def oppositeEvaluation : Hᵐᵒᵖ ≃ₗ[k] (W) :=
  (opLinearEquiv k).symm.trans (bidual k H)

local notation "E" => oppositeEvaluation k H

theorem oppositeEvaluation_apply (x : H) (p : D) :
    ((E) (op x)).ofConv p = p.ofConv x := rfl

theorem oppositeEvaluation_mul (x y : Hᵐᵒᵖ) : (E) (x*y) = (E) x * (E) y := by
  apply WithConv.ext
  apply LinearMap.ext
  intro p
  change p.ofConv (y.unop * x.unop) = _
  rw [← dualCopComul_apply k H p x.unop y.unop,← pair_comul,dualCop_comul]
  generalize dualCopComul k H p = z
  induction z with
  | tmul a b => rw [dualPair_tmul]; rfl
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]

theorem oppositeEvaluation_comul (x : Hᵐᵒᵖ) :
    TensorProduct.map (E).toLinearMap (E).toLinearMap (comul (R:=k) x) =
      comul (R:=k) ((E) x) := by
  apply (dualPair k (D)).injective
  refine TensorProduct.ext' fun p q => ?_
  obtain ⟨x,rfl⟩ := MulOpposite.op_surjective x
  rw [dual_comul,dualComul_apply,oppositeEvaluation_apply,← pair_comul,comul_op]
  generalize comul (R:=k) x = z
  induction z with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul,FiniteDual.pair_tmul,dualPair_tmul]
    rfl

/-- Evaluation identifies Hᵒᵖ with (H*ᶜᵒᵖ)*. -/
def oppositeBidual : Hᵐᵒᵖ ≃ₐc[k] (W) where
  toCoalgEquiv := {
    toLinearEquiv := E
    counit_comp := LinearMap.ext fun _ => rfl
    map_comp_comul := LinearMap.ext (oppositeEvaluation_comul k H) }
  map_mul' := oppositeEvaluation_mul k H

end CatLib.QuantumDouble
