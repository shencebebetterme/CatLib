/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:39:51 +08:00
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Divisible

/-! # Divisibility of the units of an algebraically closed field -/

@[expose] public section
namespace CatLib

/-- Over an algebraically closed field, every unit u has an n-th root
in kˣ for n > 0. This choice of roots is local to applications. -/
@[instance_reducible] noncomputable def rootableByUnitsOfIsAlgClosed
    (k : Type*) [Field k] [IsAlgClosed k] :
    RootableBy kˣ ℕ :=
  rootableByOfPowLeftSurj _ _ fun {n} hn u => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) (Nat.pos_of_ne_zero hn)
    have hne : a ≠ 0 := by
      rintro rfl
      exact u.ne_zero (ha.symm.trans (zero_pow hn))
    refine ⟨Units.mk0 a hne, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact ha

end CatLib
