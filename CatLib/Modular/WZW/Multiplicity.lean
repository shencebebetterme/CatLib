/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:58:19 +08:00
-/
module

public import CatLib.Modular.WZW.A2Adjoint
public import CatLib.Modular.WZW.Verlinde

/-! # A fusion multiplicity of two in type A₂

At level three the adjoint character takes values `0, 3, -1`. Away
from its zero set it satisfies `χ² = 2χ + 3`. Pairing with the
adjoint row of the unitary matrix therefore gives multiplicity two.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A2Adjoint
open scoped Classical

private theorem entry (a b : ℂ) (hb : b ≠ 0)
    (h : a / b = 3 ∨ a / b = -1 ∨ a / b = 0) :
    a * a * star a / b = 2 * (a * star a) + 3 * (b * star a) := by
  rcases h with h | h | h <;> rw [(div_eq_iff hb).mp h]
  · field_simp
    ring
  · field_simp
    ring
  · simp

/-- The coefficient of the adjoint character in its own square in the
level-three Verlinde algebra is exactly two. -/
theorem multiplicity :
    (DynkinType.A 2).verlinde 3 adjoint adjoint adjoint = 2 := by
  let t := DynkinType.A 2
  let S := t.normalizedS 3
  let o := Weight.vacuum t 3
  have h (b : Weight t 3) : ∑ i, S b i * star (S adjoint i) =
      if b = adjoint then 1 else 0 := by
    change (S * star S) b adjoint = _
    rw [Matrix.mem_unitaryGroup_iff.mp (t.normalizedS_unitary 3), Matrix.one_apply]
  rw [DynkinType.verlinde_eq]
  have e (i : Weight t 3) := entry _ _ (t.normalizedS_vacuum_ne_zero 3 i) (values i)
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => e i)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h adjoint, h o,
    ite_eq_left rfl, ite_eq_right ne_vacuum.symm]
  ring

end CatLib.WZW.A2Adjoint
