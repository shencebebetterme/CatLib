/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:50:54 +08:00
-/
module

public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual

/-! # The inverse antipode as an anti-coalgebra map -/

@[expose] public section
namespace CatLib.HasBijectiveAntipode

open Coalgebra HopfAlgebra
open scoped TensorProduct

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (h : HasBijectiveAntipode k H)

@[simp] theorem counit_inverse (a : H) :
    counit (R := k) (h.inverse a) = counit (R := k) a :=
  (counit_antipode (R := k) (h.inverse a)).symm.trans
    (congrArg (counit (R := k)) (h.antipode_inverse a))

/-- Inverting an anti-coalgebra isomorphism again reverses the coproduct. -/
theorem comul_inverse (a : H) :
    comul (R := k) (h.inverse a) = TensorProduct.map h.inverse.toLinearMap h.inverse.toLinearMap
      (TensorProduct.comm k H H (comul (R := k) a)) := by
  have e := LinearMap.congr_fun (comul_antipode_reverse (k := k) (H := H)) (h.inverse a)
  simp only [LinearMap.comp_apply, h.antipode_inverse, LinearEquiv.coe_coe] at e
  rw [e]
  generalize comul (R := k) (h.inverse a) = t
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add t u ht hu => simp only [map_add, ← ht, ← hu]

theorem comul_comp_inverse :
    comul ∘ₗ h.inverse.toLinearMap = TensorProduct.map h.inverse.toLinearMap h.inverse.toLinearMap ∘ₗ
      (TensorProduct.comm k H H).toLinearMap ∘ₗ comul :=
  LinearMap.ext h.comul_inverse

end CatLib.HasBijectiveAntipode
