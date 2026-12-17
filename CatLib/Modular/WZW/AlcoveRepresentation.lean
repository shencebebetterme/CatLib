/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:44:13 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralSimple
public import CatLib.Modular.WZW.AlcoveModule
public import CatLib.Modular.WZW.Representations

/-! # The alcove representations without their chosen weight bases

The specialized algebra realizes all weight projectors on an alcove
module. Its underlying finite representation remains simple, and
different labels are still distinguished after forgetting the grading.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

theorem simple_alcoveRepresentation : Simple a.alcoveModule.obj :=
  a.alcoveModule_integral.simple_obj

theorem alcoveRepresentation_cyclic (x : a.alcoveModule.obj.V) (hx : x ≠ 0)
    (y : a.alcoveModule.obj.V) : ∃ r, a.alcoveModule.obj.ρ r x = y :=
  a.alcoveModule_integral.cyclic x hx y

theorem alcoveRepresentation_iso_iff (b : Weight t k) :
    Nonempty (a.alcoveModule.obj ≅ b.alcoveModule.obj) ↔ a = b :=
  (a.alcoveModule_integral.iso_iff b.alcoveModule_integral).trans (a.alcoveModule_iso_iff b)

theorem alcoveRepresentation_hom_eq_zero {b : Weight t k} (hne : a ≠ b)
    (f : a.alcoveModule.obj ⟶ b.alcoveModule.obj) : f = 0 := by
  let e := a.alcoveModule_integral.homEquiv b.alcoveModule_integral
  rw [← e.apply_symm_apply f, a.alcoveModule_hom_eq_zero hne (e.symm f), map_zero]

/-- An embedding of all alcove labels into the ambient simple classes. -/
def alcoveRepresentationClasses (t : DynkinType) (k : ℕ) :
    Weight t k ↪ SimpleClass (t.Representations k) where
  toFun a := SimpleClass.of a.alcoveModule.obj
  inj' a b e := (a.alcoveRepresentation_iso_iff b).mp (SimpleClass.of_eq_iff.mp e)

end CatLib.WZW.Weight
