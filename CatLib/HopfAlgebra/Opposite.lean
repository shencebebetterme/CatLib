/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:08:33 +08:00
-/
module

public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.Coopposite
public import CatLib.HopfAlgebra.Transport
public import Mathlib.RingTheory.Coalgebra.MulOpposite

/-! # Opposite multiplication on a bialgebra (EGNO 5.3.17–18)

Mathlib already transports a coalgebra to the opposite algebra by applying
`op` on both legs. Reversing multiplication in the convolution identities
therefore has the same effect as reversing the coproduct and interchanging
the identities. In particular, the inverse antipode of the coopposite works
for the opposite too. It follows from `CatLib.antipode_bialgEquiv` that the
bialgebra equivalences below are Hopf isomorphisms.
-/

@[expose] public section
noncomputable section
namespace MulOpposite

open CatLib Coalgebra HopfAlgebra TensorProduct

section Bialgebra
variable {R H : Type*} [CommSemiring R] [Semiring H]

/-- Applying `op` on each tensor factor reverses multiplication. -/
theorem map_op_mul [Algebra R H] (s t : H ⊗[R] H) :
    TensorProduct.map (opLinearEquiv R).toLinearMap (opLinearEquiv R).toLinearMap (s * t) =
      TensorProduct.map (opLinearEquiv R).toLinearMap (opLinearEquiv R).toLinearMap t *
      TensorProduct.map (opLinearEquiv R).toLinearMap (opLinearEquiv R).toLinearMap s := by
  induction s with
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, mul_add]
  | tmul x y =>
    induction t with
    | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, add_mul]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]

variable [Bialgebra R H]

/-- EGNO 5.3.18. The opposite algebra has the original coproduct and counit. -/
instance bialgebra : Bialgebra R Hᵐᵒᵖ := by
  refine Bialgebra.mk' R Hᵐᵒᵖ ?_ ?_ ?_ ?_
  · exact Bialgebra.counit_one (R := R) (A := H)
  · intro x y
    exact (Bialgebra.counit_mul (R := R) y.unop x.unop).trans (mul_comm _ _)
  · simp [comul_def, Algebra.TensorProduct.one_def]
  · intro x y
    simp only [comul_def, LinearMap.comp_apply, coe_opLinearEquiv_symm_toLinearMap,
      unop_mul, Bialgebra.comul_mul, map_op_mul]

variable (R)

@[simp] theorem counit_op (x : H) : counit (R := R) (op x) = counit (R := R) x := rfl

theorem comul_op (x : H) :
    comul (R := R) (op x) =
      TensorProduct.map (opLinearEquiv R).toLinearMap (opLinearEquiv R).toLinearMap
        (comul (R := R) x) := rfl

end Bialgebra

section Hopf
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (h : HasBijectiveAntipode k H)

/-- The inverse antipode transported to the opposite vector space. -/
def opInverse : Hᵐᵒᵖ ≃ₗ[k] Hᵐᵒᵖ :=
  (opLinearEquiv k).symm.trans (h.inverse.trans (opLinearEquiv k))

/-- EGNO 5.3.17(i), equation (5.6). Reverse multiplication, retain both
coalgebra maps and replace the antipode with its inverse. -/
@[instance_reducible] def hopfAlgebra : HopfAlgebra k Hᵐᵒᵖ where
  antipode := (opInverse h).toLinearMap
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun x => ?_
    let _ := Coopposite.hopfAlgebra h
    apply (opLinearEquiv k (M := H)).symm.injective
    change unop (LinearMap.mul' k Hᵐᵒᵖ ((opInverse h).toLinearMap.rTensor Hᵐᵒᵖ
      (comul (R := k) (op x.unop)))) = algebraMap k H (counit (R := k) x.unop)
    have eq := mul_antipode_lTensor_comul_apply (R := k) (Coopposite.of x.unop)
    change LinearMap.mul' k H (h.inverse.toLinearMap.lTensor H
      (TensorProduct.comm k H H (comul (R := k) x.unop))) = _ at eq
    refine Eq.trans ?_ eq
    rw [comul_op]
    generalize comul (R := k) x.unop = z
    induction z with
    | tmul a b => rfl
    | add s t hs ht => simp only [map_add, unop_add, hs, ht]
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun x => ?_
    let _ := Coopposite.hopfAlgebra h
    apply (opLinearEquiv k (M := H)).symm.injective
    change unop (LinearMap.mul' k Hᵐᵒᵖ ((opInverse h).toLinearMap.lTensor Hᵐᵒᵖ
      (comul (R := k) (op x.unop)))) = algebraMap k H (counit (R := k) x.unop)
    have eq := mul_antipode_rTensor_comul_apply (R := k) (Coopposite.of x.unop)
    change LinearMap.mul' k H (h.inverse.toLinearMap.rTensor H
      (TensorProduct.comm k H H (comul (R := k) x.unop))) = _ at eq
    refine Eq.trans ?_ eq
    rw [comul_op]
    generalize comul (R := k) x.unop = z
    induction z with
    | tmul a b => rfl
    | add s t hs ht => simp only [map_add, unop_add, hs, ht]

theorem antipode_op (x : H) :
    letI := hopfAlgebra h
    antipode k (op x) = op (h.inverse x) := rfl

theorem antipode_bijective :
    letI := hopfAlgebra h
    HasBijectiveAntipode k Hᵐᵒᵖ :=
  (opInverse h).bijective

/-- EGNO 5.3.17(i), equation (5.8). Reverse both operations. -/
@[instance_reducible] def hopfAlgebraOpCop : HopfAlgebra k (Coopposite Hᵐᵒᵖ) :=
  letI := hopfAlgebra h
  Coopposite.hopfAlgebra (antipode_bijective h)

/-- The two inversions of the antipode cancel. -/
theorem antipode_opCop (x : H) :
    letI := hopfAlgebraOpCop h
    antipode k (Coopposite.of (op x)) = Coopposite.of (op (antipode k x)) := by
  let _ := hopfAlgebra h
  change Coopposite.of ((antipode_bijective h).inverse (op x)) = _
  have inv : antipode k (op (antipode k x)) = op x := by
    rw [antipode_op h, h.inverse_antipode]
  exact congrArg Coopposite.of
    (inv ▸ (antipode_bijective h).inverse_antipode (op (antipode k x)))

theorem antipode_opCop_bijective :
    letI := hopfAlgebraOpCop h
    HasBijectiveAntipode k (Coopposite Hᵐᵒᵖ) :=
  letI := hopfAlgebra h
  Coopposite.antipode_bijective (antipode_bijective h)

/-- The image under the antipode has the two coproduct legs interchanged. -/
theorem comul_op_antipode (x : H) :
    comul (R := k) (op (antipode k x)) =
      TensorProduct.map (antipodeAlgHomOp k H).toLinearMap (antipodeAlgHomOp k H).toLinearMap
        (TensorProduct.comm k H H (comul (R := k) x)) := by
  have eq := LinearMap.congr_fun (comul_antipode_reverse (k := k)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at eq
  rw [comul_op, eq, TensorProduct.map_map]
  rfl

/-- The bijective antipode as an algebra equivalence to the opposite algebra. -/
def antipodeAlgEquivOp : H ≃ₐ[k] Hᵐᵒᵖ :=
  .ofBijective (antipodeAlgHomOp k H) (op_bijective.comp h)

set_option backward.isDefEq.respectTransparency false in
/-- EGNO 5.3.17(i). The antipode identifies the coopposite with the opposite. -/
def cooppositeEquivOp : Coopposite H ≃ₐc[k] Hᵐᵒᵖ :=
  .ofAlgEquiv (antipodeAlgEquivOp (H := H) h)
    (AlgHom.ext fun x => counit_antipode (R := k) (Coopposite.uncoop x))
    (AlgHom.ext fun x => (comul_op_antipode (k := k) (Coopposite.uncoop x)).symm)

@[simp] theorem cooppositeEquivOp_of (x : H) :
    cooppositeEquivOp h (Coopposite.of x) = op (antipode k x) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- EGNO 5.3.17(i). The antipode identifies the original bialgebra with the
one obtained by reversing both product and coproduct. -/
def antipodeEquivOpCop : H ≃ₐc[k] Coopposite Hᵐᵒᵖ :=
  .ofAlgEquiv (antipodeAlgEquivOp (H := H) h)
    (AlgHom.ext fun x => counit_antipode (R := k) x)
    (AlgHom.ext fun x => by
      change TensorProduct.map (antipodeAlgHomOp k H).toLinearMap
        (antipodeAlgHomOp k H).toLinearMap (comul (R := k) x) =
        TensorProduct.comm k Hᵐᵒᵖ Hᵐᵒᵖ (comul (R := k) (op (antipode k x)))
      rw [comul_op_antipode, TensorProduct.map_comm, TensorProduct.comm_comm])

@[simp] theorem antipodeEquivOpCop_apply (x : H) :
    antipodeEquivOpCop h x = Coopposite.of (op (antipode k x)) := rfl

end Hopf
end MulOpposite
