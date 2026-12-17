/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:04:31 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Functions on a finite monoid or group (EGNO 5.2.6 and 5.9.3)

The algebra is the ordinary pointwise algebra of functions. Open the scope
`CatLib.FiniteFunctions` to use the coalgebra structure induced by the
monoid law and, for a group, the antipode induced by inversion.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions

open FiniteDual
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

variable {k M : Type*} [Field k]

/-- Evaluation at a point, as a linear form. -/
abbrev ev (k : Type*) [Field k] (x : M) : Module.Dual k (M → k) := LinearMap.proj x

theorem tensor_ext {s t : (M → k) ⊗[k] (M → k)}
    (h : ∀ x y, pair (ev k x) (ev k y) s = pair (ev k x) (ev k y) t) : s = t :=
  FiniteDual.tensor_ext (ev k) (ev k) (fun _ _ => funext) (fun _ _ => funext) h

theorem tensor₃_ext {s t : (M → k) ⊗[k] ((M → k) ⊗[k] (M → k))}
    (h : ∀ x y z, pair (ev k x) (pair (ev k y) (ev k z)) s =
      pair (ev k x) (pair (ev k y) (ev k z)) t) : s = t :=
  FiniteDual.tensor_ext (ev k) (fun yz : M × M => pair (ev k yz.1) (ev k yz.2))
    (fun _ _ => funext) (fun _ _ e => tensor_ext fun y z => e (y, z))
    (fun x yz => h x yz.1 yz.2)

variable [Monoid M] [Finite M]

/-- The comultiplication is pullback along multiplication. The right-hand tensor
factor is the outer function argument in `piScalarRight`. -/
def coproduct (k M : Type*) [Field k] [Monoid M] [Finite M] :
    (M → k) →ₐ[k] (M → k) ⊗[k] (M → k) := by
  letI := Fintype.ofFinite M
  exact (Algebra.TensorProduct.piScalarRight k k (M → k) M).symm.toAlgHom.comp
    (AlgHom.pi fun y => AlgHom.pi fun x => Pi.evalAlgHom k (fun _ : M => k) (x * y))

theorem pair_coproduct (f : M → k) (x y : M) :
    pair (ev k x) (ev k y) (coproduct k M f) = f (x * y) := by
  let := Fintype.ofFinite M
  let e := Algebra.TensorProduct.piScalarRight k k (M → k) M
  have h (t : (M → k) ⊗[k] (M → k)) : pair (ev k x) (ev k y) t = e t y x := by
    induction t with
    | tmul a b => exact mul_comm (a x) (b y)
    | add a b ha hb => simp [ha, hb]
  rw [h]
  exact congrFun (congrFun (e.apply_symm_apply (fun y x => f (x * y))) y) x

/-- The algebra of functions on a finite monoid, as a bialgebra. -/
scoped instance bialgebra : Bialgebra k (M → k) := by
  let d := coproduct k M
  let e := Pi.evalAlgHom k (fun _ : M => k) 1
  refine Bialgebra.ofAlgHom d e ?_ ?_ ?_
  · apply AlgHom.ext
    intro f
    apply tensor₃_ext
    intro x y z
    let p := pair (ev k x) (pair (ev k y) (ev k z))
    have lhs (t : (M → k) ⊗[k] (M → k)) :
        p (TensorProduct.assoc k _ _ _ (d.toLinearMap.rTensor _ t)) =
          pair (ev k (x*y)) (ev k z) t := by
      induction t with
      | tmul a b =>
        simp only [LinearMap.rTensor_tmul, pair_tmul]
        change p (TensorProduct.assoc k _ _ _ (coproduct k M a ⊗ₜ[k] b)) = a (x*y) * b z
        rw [← pair_coproduct a x y]
        generalize coproduct k M a = u
        induction u with
        | tmul c l => exact (mul_assoc (c x) (l y) (b z)).symm
        | add c l hc hl => simp only [TensorProduct.add_tmul, map_add, add_mul, hc, hl]
      | add a b ha hb => simp only [map_add, ha, hb]
    have rhs (t : (M → k) ⊗[k] (M → k)) :
        p (d.toLinearMap.lTensor _ t) = pair (ev k x) (ev k (y*z)) t := by
      induction t with
      | tmul a b => exact congrArg (a x * ·) (pair_coproduct b y z)
      | add a b ha hb => simp only [map_add, ha, hb]
    change p (TensorProduct.assoc k _ _ _ (d.toLinearMap.rTensor _ (coproduct k M f))) =
      p (d.toLinearMap.lTensor _ (coproduct k M f))
    rw [lhs, rhs, pair_coproduct, pair_coproduct, mul_assoc]
  · apply AlgHom.ext
    intro f
    apply (TensorProduct.lid k (M → k)).injective
    funext x
    have h (t : (M → k) ⊗[k] (M → k)) :
        TensorProduct.lid k _ (e.toLinearMap.rTensor _ t) x = pair (ev k 1) (ev k x) t := by
      induction t with
      | tmul a b => rfl
      | add a b ha hb => simp [ha, hb]
    change TensorProduct.lid k _ (e.toLinearMap.rTensor _ (coproduct k M f)) x =
      TensorProduct.lid k _ ((1 : k) ⊗ₜ[k] f) x
    rw [h, pair_coproduct, one_mul, TensorProduct.lid_tmul, one_smul]
  · apply AlgHom.ext
    intro f
    apply (TensorProduct.rid k (M → k)).injective
    funext x
    have h (t : (M → k) ⊗[k] (M → k)) :
        TensorProduct.rid k _ (e.toLinearMap.lTensor _ t) x = pair (ev k x) (ev k 1) t := by
      induction t with
      | tmul a b => exact mul_comm (b 1) (a x)
      | add a b ha hb => simp [ha, hb]
    change TensorProduct.rid k _ (e.toLinearMap.lTensor _ (coproduct k M f)) x =
      TensorProduct.rid k _ (f ⊗ₜ[k] (1 : k)) x
    rw [h, pair_coproduct, mul_one, TensorProduct.rid_tmul, one_smul]

@[simp] theorem counit_apply (f : M → k) : Coalgebra.counit (R := k) f = f 1 := rfl

@[simp] theorem comul_apply (f : M → k) (x y : M) :
    pair (ev k x) (ev k y) (Coalgebra.comul (R := k) f) = f (x*y) :=
  pair_coproduct f x y

variable {G : Type*} [Group G] [Finite G]

/-- The antipode acts by inversion of the argument. -/
scoped instance hopfAlgebra : HopfAlgebra k (G → k) where
  antipode := LinearMap.pi fun x => ev k x⁻¹
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext
    intro f
    funext x
    have h (t : (G → k) ⊗[k] (G → k)) :
        LinearMap.mul' k _ ((LinearMap.pi fun y => ev k y⁻¹).rTensor (G → k) t) x =
          pair (ev k x⁻¹) (ev k x) t := by
      induction t with
      | tmul a b => rfl
      | add a b ha hb => simp [ha, hb]
    exact (h (Coalgebra.comul f)).trans ((comul_apply f x⁻¹ x).trans (congrArg f (inv_mul_cancel x)))
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext
    intro f
    funext x
    have h (t : (G → k) ⊗[k] (G → k)) :
        LinearMap.mul' k _ ((LinearMap.pi fun y => ev k y⁻¹).lTensor (G → k) t) x =
          pair (ev k x) (ev k x⁻¹) t := by
      induction t with
      | tmul a b => rfl
      | add a b ha hb => simp [ha, hb]
    exact (h (Coalgebra.comul f)).trans ((comul_apply f x x⁻¹).trans (congrArg f (mul_inv_cancel x)))

@[simp] theorem antipode_apply (f : G → k) (x : G) :
    HopfAlgebra.antipode k f x = f x⁻¹ := rfl

end CatLib.FiniteFunctions
