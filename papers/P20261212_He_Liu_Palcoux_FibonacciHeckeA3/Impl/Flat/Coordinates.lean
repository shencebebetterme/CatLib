/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Network

/-! # Reading the last edge in path order -/

@[expose] public section
namespace CatLib.MoritaClassification.Flat
open AlgebraX5 CatLib.Connection

/-- Equality of entries stored with different common denominators. -/
theorem ratio {x y : Quad} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (eq : Quad.scale n x = Quad.scale m y) :
    x.val / m = y.val / n := by
  have h := congrArg Quad.val eq
  rw [Quad.val_scale,Quad.val_scale] at h
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne'),mul_comm,mul_comm y.val]
  exact h

theorem path_ext {d : Label → Label → ℕ} {x y : Label}
    {p q : Pair d d x y}
    (e : p.1 = q.1 ∧ p.2.1.val = q.2.1.val ∧ p.2.2.val = q.2.2.val) :
    p = q := by
  obtain ⟨j,a,b⟩ := p
  obtain ⟨k,c,f⟩ := q
  change j = k ∧ a.val = c.val ∧ b.val = f.val at e
  obtain ⟨rfl,h,g⟩ := e
  rw [Fin.ext h,Fin.ext g]

end CatLib.MoritaClassification.Flat
