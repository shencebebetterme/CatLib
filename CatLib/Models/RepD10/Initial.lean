/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:18:04 +08:00
-/
module

public import CatLib.Models.RepD10.Gauge
import Mathlib.Tactic.LinearCombination

/-! # Sign and dimension in a fixed dihedral gauge

The pentagons with one sign show that the mixed scalar is a sign.
In the four-doublet pentagon, the other output channel would have the
same equation if this sign were positive. Its right hand side changes
from zero to one, forcing the negative sign and the diagonal entry 1/2.
-/

@[expose] public section
namespace CatLib.RepD10.Symbols
open FSymbol FusionMat

structure Initial (F : Table) : Prop where
  f123323 : F 1 2 3 3 2 3 = -1
  f132232 : F 1 3 2 2 3 2 = 1
  f132333 : F 1 3 2 3 3 3 = -1
  f212122 : F 2 1 2 1 2 2 = 1
  f212322 : F 2 1 2 3 2 2 = -1
  f222233 : F 2 2 2 2 3 3 = 0
  f222200 : F 2 2 2 2 0 0 = 1/2
  f222203 : F 2 2 2 2 0 3 = 1
  f232333 : F 2 3 2 3 3 3 = 0

set_option maxHeartbeats 2000000 in
theorem initial {F G : Table} (h : Coherent N F G 0) (v : Fixed F) : Initial F := by
  have l : ∀ {t u y}, N t u y → F 0 t u y t y = 1 :=
    h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 unit_left
  have m : ∀ a b c, N a b c → F a 0 b c a b = 1 := h.2.2.2.1
  have zero₁ := h.2.1 2 2 2 2 3 3 3 3 3
  have zero₂ := h.2.1 2 2 2 2 3 3 3 3 2
  have mixed := h.2.1 1 2 2 2 3 2 3 3 3
  have square := h.2.1 1 2 3 2 3 2 3 2 3
  have other := h.2.1 1 3 2 3 3 3 2 2 3
  have unit := h.2.1 2 1 3 2 1 2 2 2 2
  have paired := h.2.1 2 1 2 3 2 2 3 3 3
  have sign := h.2.1 2 2 2 2 1 0 2 3 2
  have plane := h.2.1 2 2 2 2 3 0 2 3 2
  have left := h.2.1 2 2 3 2 3 0 3 3 3
  have right := h.2.1 2 2 2 2 3 0 2 3 3
  have corner := h.2.1 2 2 3 2 3 3 2 2 3
  simp (disch := decide +kernel) only [Fin.sum_univ_four, h.1.eq_zero, l, m,
    v.f122323, v.f213223, v.f222333, v.f223233, v.f223302, v.f232122, v.f232332,
    zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
    at zero₁ zero₂ mixed square other unit paired sign plane left right corner
  have nz : F 1 2 3 3 2 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have nz' : F 3 2 3 3 2 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have nz'' : F 3 3 2 3 2 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  rw [← mixed] at other square
  have a10 : F 1 3 2 2 3 2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero nz nz')
    linear_combination -other
  have a17 := unit.trans a10
  have a18 : F 2 1 2 3 2 2 = F 1 2 3 3 2 3 := by
    apply mul_right_cancel₀ nz
    linear_combination square - paired
  rw [a17, ← zero₂, mul_zero, add_zero, mul_one] at sign
  rw [a18, ← zero₂, mul_zero, add_zero] at plane
  have a8 : F 1 2 3 3 2 3 = -1 := by
    rcases mul_eq_zero.mp (show (F 1 2 3 3 2 3 - 1) * (F 1 2 3 3 2 3 + 1) = 0 by
      linear_combination -square) with pos|neg
    · rw [sub_eq_zero.mp pos,mul_one] at plane
      exact (zero_ne_one (sign.trans plane.symm)).elim
    · exact eq_neg_of_add_eq_zero_left neg
  rw [← zero₁,mul_zero,add_zero] at left
  have a26 : F 2 2 2 2 0 3 = 1 := by
    apply mul_right_cancel₀ (show F 2 3 2 3 2 3 ≠ 0 by rwa [← corner])
    linear_combination left - right
  rw [a26,mul_one] at sign
  rw [a8,a26,mul_one] at plane
  have a24 : F 2 2 2 2 0 0 = 1/2 := by linear_combination -(sign + plane)/2
  exact ⟨a8,a10,mixed.symm.trans a8,a17,a18.trans a8,zero₂.symm,a24,a26,zero₁.symm⟩

end CatLib.RepD10.Symbols
