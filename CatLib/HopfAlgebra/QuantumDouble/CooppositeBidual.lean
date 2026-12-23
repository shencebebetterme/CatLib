/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:34:22 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.HopfAlgebra.AntipodeComultiplication

/-! # Iterating the coopposite Hopf dual -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

local notation "D" => WithConv (Dual k H)
local notation "V" => Coopposite (D)
local notation "W" => WithConv (Dual k (V))
attribute [local instance] dualHopfAlgebra
local instance finiteD : FiniteDimensional k (D) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
local instance hopfV : HopfAlgebra k (V) :=
  Coopposite.hopfAlgebra (finite_antipode_bijective k (D))

local instance hopfW : HopfAlgebra k (W) := dualHopfAlgebra k (V)
local instance coalW : Coalgebra k (W) := (hopfW k H).toCoalgebra

/-- Evaluation at the antipode rather than at the original element
compensates for the two reversals of order. -/
def reverseEvaluation : H ≃ₗ[k] Coopposite (W) :=
  (LinearEquiv.ofBijective (antipode k (A:=H)) (finite_antipode_bijective k H)).trans
    (bidual k H)

local notation "E" => reverseEvaluation k H

theorem reverseEvaluation_apply (x : H) (f : V) :
    (Coopposite.uncoop ((E) x)).ofConv f = (Coopposite.uncoop f).ofConv (antipode k x) := rfl

theorem reverseEvaluation_mul (x y : H) : (E) (x*y) = (E) x * (E) y := by
  apply (Coopposite.equiv k (W)).injective
  apply WithConv.ext
  apply LinearMap.ext
  intro f
  change (Coopposite.uncoop f).ofConv (antipode k (x*y)) =
    (Coopposite.uncoop ((E) x) * Coopposite.uncoop ((E) y)).ofConv f
  rw [antipode_mul_antidistrib,← dualCopComul_apply k H (Coopposite.uncoop f) (antipode k x)
    (antipode k y),← pair_comul]
  have h : comul (R:=k) f = dualCopComul k H (Coopposite.uncoop f) := by
    change TensorProduct.comm k (D) (D) (comul (R:=k) (Coopposite.uncoop f)) = _
    rw [dual_comul]
    rfl
  rw [h]
  generalize dualCopComul k H (Coopposite.uncoop f) = z
  induction z with
  | tmul a b => rw [dualPair_tmul]; rfl
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]

theorem reverseEvaluation_comul (x : H) :
    TensorProduct.map (E).toLinearMap (E).toLinearMap (comul (R:=k) x) =
      comul (R:=k) ((E) x) := by
  apply (dualPair k (V)).injective
  refine TensorProduct.ext' fun f g => ?_
  have h : comul (R:=k) ((E) x) = dualCopComul k (V) (Coopposite.uncoop ((E) x)) := by
    change TensorProduct.comm k (W) (W) (comul (R:=k) (Coopposite.uncoop ((E) x))) = _
    rw [dual_comul]
    rfl
  rw [h,dualCopComul_apply,reverseEvaluation_apply,Coopposite.uncoop_mul,← pair_comul]
  have rev : comul (R:=k) (antipode k x) = TensorProduct.map (antipode k) (antipode k)
      (TensorProduct.comm k H H (comul (R:=k) x)) :=
    LinearMap.congr_fun comul_antipode_reverse x
  rw [rev]
  generalize comul (R:=k) x = z
  induction z with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul,TensorProduct.comm_tmul,TensorProduct.map_tmul,FiniteDual.pair_tmul,
      mul_comm]
    exact dualPair_tmul k (V) (Coopposite.uncoop ((E) a)) (Coopposite.uncoop ((E) b)) f g

/-- The bidual identification for the Hopf algebra appearing in Basak–Gelaki §5. -/
def reversedBidual : H ≃ₐc[k] Coopposite (W) where
  toCoalgEquiv := {
    toLinearEquiv := E
    counit_comp := LinearMap.ext fun x => (counit_antipode (R:=k) x)
    map_comp_comul := LinearMap.ext (reverseEvaluation_comul k H) }
  map_mul' := reverseEvaluation_mul k H

end CatLib.QuantumDouble
