/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:43:52 +08:00
-/
module

public import CatLib.HopfAlgebra.AntipodePeriod
public import CatLib.HopfAlgebra.QuantumDouble.RadfordFourth
public import CatLib.HopfAlgebra.GroupLikeOrder

/-! # The order of the antipode divides four times the dimension

The two grouplikes in the normal form of the double commute. Each has
order dividing dim H by Nichols–Zoeller. Drinfeld's fourth-power
identity can therefore be iterated exactly dim H times. The integral
argument also supplies the order bound for independent universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra HopfAlgebra WithConv Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "S" => antipode k (A := H)
local notation "q" => quasitriangular k H
local notation "a" => drinfeldDistinguished k H
local notation "χ" => drinfeldCharacter k H
local notation "N" => finrank k H
attribute [local instance] dualCopHopfAlgebra

private theorem conv_groupLike (f h : D) (b : GroupLike k H) :
    (f*h).ofConv b.val = f.ofConv b.val * h.ofConv b.val := by
  rw [LinearMap.convMul_apply, b.isGroupLikeElem_val.comul_eq_tmul_self]
  rfl

theorem winding_groupLike (c : GroupLike k D) (b : GroupLike k H) : winding k H c b.val = b.val := by
  apply (Module.Basis.ofVectorSpace k H).eval_injective
  refine LinearMap.ext fun f => ?_
  have h := winding_pair k H c b.val (toConv f)
  rw [conv_groupLike, conv_groupLike] at h
  have id : ((c⁻¹).val * c.val).ofConv b.val = 1 := by
    rw [← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one]
    exact b.isGroupLikeElem_val.counit_eq_one
  rw [conv_groupLike] at id
  change f (winding k H c b.val) = f b.val
  calc _ = _ := h
       _ = f b.val * ((c⁻¹).val.ofConv b.val * c.val.ofConv b.val) := by ring
       _ = _ := by rw [id, mul_one]

theorem dual_algebra_groupLike_commute (b : GroupLike k H) (c : GroupLike k D) :
    Commute (dualGroupLikeUnits k H c) (algebraGroupLikeUnits k H b) := by
  apply Units.ext
  exact (character_mul_generator k H c b.val).trans (by rw [winding_groupLike]; rfl)

theorem drinfeldG_pow_finrank : (q).drinfeldG ^ (N) = 1 := by
  have ha := orderOf_dvd_iff_pow_eq_one.mp (orderOf_groupLike_dvd_finrank k H (a))
  let : FiniteDimensional k (D) := Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
  have hc := orderOf_dvd_iff_pow_eq_one.mp (orderOf_groupLike_dvd_finrank k (D) (χ))
  have dim : finrank k (D) = (N) := (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq.trans
    (Subspace.dual_finrank_eq ..)
  rw [dim] at hc
  have comm := (dual_algebra_groupLike_commute k H (a) (χ)).symm.inv_right
  rw [drinfeldG_eq_units, comm.mul_pow, ← map_pow, ha, map_one, one_mul,
    inv_pow, ← map_pow, hc, map_one, inv_one]

/-- Iterating the inner automorphism inside the double computes every
multiple of the fourth power on the embedded Hopf algebra. -/
theorem fourth_iterate (n : ℕ) (x : H) :
    ofAlgebra k H (((S ^ 4) ^ n) x) =
      ((q).drinfeldG ^ n).inv * ofAlgebra k H x * ((q).drinfeldG ^ n).val := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (S ^ 4), Module.End.mul_apply, ih]
    have h : ofAlgebra k H ((S ^ 4) x) = (q).drinfeldG.inv * ofAlgebra k H x * (q).drinfeldG.val := by
      change ofAlgebra k H (S (S (S (S x)))) = _
      simp only [← antipode_ofAlgebra]
      exact (q).antipode_fourth _
    rw [h, pow_succ' (q).drinfeldG]
    change _ = (((q).drinfeldG ^ n).inv * (q).drinfeldG.inv) * _ * ((q).drinfeldG.val * ((q).drinfeldG ^ n).val)
    simp only [mul_assoc]

end CatLib.QuantumDouble

namespace CatLib.QuantumDouble

/-- EGNO 8.9.9, for the order in the monoid of linear endomorphisms.
The algebra and its field can lie in different universes. -/
theorem antipode_order_dvd (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    orderOf (HopfAlgebra.antipode k (A := H)) ∣ 4 * Module.finrank k H :=
  finite_antipode_order_dvd k H

end CatLib.QuantumDouble
