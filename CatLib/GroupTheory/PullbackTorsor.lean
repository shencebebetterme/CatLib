/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:52:16 +08:00
-/
module

public import Mathlib.Algebra.Torsor.Basic

/-! # Transport of torsor structures along equivalences -/

@[expose] public section
noncomputable section
namespace CatLib

/-- Transport an additive torsor along a bijection of its point set. -/
@[instance_reducible] def pullbackAddTorsor {A X Y : Type*} [AddGroup A] (e : X ≃ Y)
    (t : AddTorsor A Y) : AddTorsor A X := by
  letI := t
  exact {
    nonempty := e.nonempty_congr.mpr t.nonempty
    vadd := fun a x => e.symm (a +ᵥ e x)
    vsub := fun x y => e x -ᵥ e y
    zero_vadd := fun x => by
      change e.symm ((0 : A) +ᵥ e x) = x
      rw [zero_vadd, Equiv.symm_apply_apply]
    add_vadd := fun a b x => by
      change e.symm ((a + b) +ᵥ e x) = e.symm (a +ᵥ e (e.symm (b +ᵥ e x)))
      rw [add_vadd, Equiv.apply_symm_apply]
    vsub_vadd' := fun x y => by
      change e.symm ((e x -ᵥ e y) +ᵥ e y) = x
      rw [vsub_vadd, Equiv.symm_apply_apply]
    vadd_vsub' := fun a x => by
      change e (e.symm (a +ᵥ e x)) -ᵥ e x = a
      rw [Equiv.apply_symm_apply, vadd_vsub] }

end CatLib
