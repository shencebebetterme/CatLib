/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:41:23 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.SingleCoefficient
public import CatLib.HopfAlgebra.CoendReconstruction

/-! # Recovering a coalgebra from the forgetful functor

For an arbitrary coalgebra, send a coefficient to the element representing
its functional on the convolution dual. Rationality gives existence. Cyclic
submodules prove injectivity, and the finite quotients attached to individual
coalgebra elements detect surjectivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Limits MatrixCoefficient WithConv
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "D" => WithConv (H →ₗ[k] k)
local notation "U" => forget k H

/-- Each functional acts naturally on the underlying spaces of comodules. -/
def dualAction (l : D) : End U :=
  ⟨{ app X := ModuleCat.ofHom (l • (LinearMap.id : X.obj →ₗ[k] X.obj))
     naturality := by
       intro X Y f
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       exact (map_smul f.hom.hom l (show X.obj from x)).symm }⟩

@[simp] theorem dualAction_apply (l : D) (X : FiniteRightComodule k H) (x : X.obj) :
    ((dualAction k H l).asHom.app X).hom x = (show X.obj from l • x) := rfl

theorem dualAction_one : dualAction k H 1 = 1 := by
  apply End.ext
  exact NatTrans.ext (funext fun X => ModuleCat.hom_ext
    (LinearMap.ext fun x => one_smul D (show X.obj from x)))

theorem dualAction_mul (l m : D) : dualAction k H (l * m) = dualAction k H l * dualAction k H m := by
  apply End.ext
  exact NatTrans.ext (funext fun X => ModuleCat.hom_ext
    (LinearMap.ext fun x => mul_smul l m (show X.obj from x)))

/-- Test on the quotient of the dual by the evaluation ideal of each element. -/
theorem dualAction_injective : Function.Injective (dualAction k H) := by
  intro l m h
  refine WithConv.ext (LinearMap.ext fun t => ?_)
  let I := Coradical.evaluationIdeal k t
  let B := D ⧸ I
  let X : FiniteRightComodule k H := ⟨ModuleCat.of D B, Coradical.rational_quotient k t⟩
  have eq := congrArg (fun a : End U => (a.asHom.app X).hom (1 : B)) h
  change Ideal.Quotient.mk I l * 1 = Ideal.Quotient.mk I m * 1 at eq
  rw [mul_one, mul_one] at eq
  have h0 : l - m ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, eq, sub_self])
  exact sub_eq_zero.mp (Coradical.eval_zero k h0)

omit [Coalgebra k H] in
theorem functional_ext (c d : H) (h : ∀ a : D, a.ofConv c = a.ofConv d) : c = d := by
  apply (Module.Free.chooseBasis k H).eval_injective
  exact LinearMap.ext fun l => h (toConv l)

variable [HasCoend (bifunctor (forget k H))]
local notation "Q" => Coend (forget k H)

/-- Every coefficient of the forgetful functor is represented by a coalgebra element. -/
theorem exists_representative (z : Q) :
    ∃ c : H, ∀ a : D, evaluate U (dualAction k H a) z = a.ofConv c := by
  obtain ⟨X, φ, x, rfl⟩ := exists_coeff U z
  obtain ⟨c, hc⟩ := X.property.2 x φ
  exact ⟨c, fun a => (evaluate_coeff U _ _ _ _).trans (hc a)⟩

/-- Evaluate a coefficient in the original coalgebra. -/
def recoverCoeff : Q →ₗ[k] H where
  toFun z := (exists_representative k H z).choose
  map_add' x y := by
    apply functional_ext k H
    intro a
    rw [← (exists_representative k H (x + y)).choose_spec a, map_add, map_add,
      (exists_representative k H x).choose_spec a, (exists_representative k H y).choose_spec a]
  map_smul' r x := by
    apply functional_ext k H
    intro a
    rw [RingHom.id_apply, ← (exists_representative k H (r • x)).choose_spec a, map_smul,
      map_smul, (exists_representative k H x).choose_spec a]

theorem eval_recoverCoeff (a : D) (z : Q) :
    a.ofConv (recoverCoeff k H z) = evaluate U (dualAction k H a) z :=
  ((exists_representative k H z).choose_spec a).symm

theorem recoverCoeff_coeff (a : D) (X : FiniteRightComodule k H)
    (φ : Module.Dual k X.obj) (x : X.obj) :
    a.ofConv (recoverCoeff k H (coeff U X φ x)) = φ (a • x) := by
  rw [eval_recoverCoeff, evaluate_coeff]
  rfl

theorem recoverCoeff_injective : Function.Injective (recoverCoeff k H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨X, φ, x, rfl⟩ := exists_coeff U z
  apply evaluate_ext U
  intro a
  obtain ⟨l, hl⟩ := exists_smul a X x
  rw [map_zero, evaluate_coeff, hl]
  exact (recoverCoeff_coeff k H l X φ x).symm.trans (by rw [hz, map_zero])

theorem recoverCoeff_surjective : Function.Surjective (recoverCoeff k H) := by
  apply LinearMap.dualMap_injective_iff.mp
  intro l m h
  suffices dualAction k H (toConv l) = dualAction k H (toConv m) by
    exact toConv_injective (dualAction_injective k H this)
  apply (endEquivDual U).injective
  refine LinearMap.ext fun z => ?_
  change evaluate U (dualAction k H (toConv l)) z = evaluate U (dualAction k H (toConv m)) z
  rw [← eval_recoverCoeff, ← eval_recoverCoeff]
  exact LinearMap.congr_fun h z

end CatLib.FiniteRightComodule
