/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:50:32 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticPhase.Even

/-! # Quadratic sums on integral and half-integral translates -/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticPhase
open AddChar Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} [NeZero (4*n)]


def translate (n : ℕ) (d : ℤ) (i : ZMod (4*n)) : ℂ :=
  exp (((d:ℂ) + 2*i.val)^2 * (Real.pi * I) / (8*n))

theorem translate_shift (d j : ℤ) (i : ZMod (4*n)) :
    translate n d (i+j) = translate n (d+2*j) i := by
  have hn : 0 < n := by have := NeZero.ne (4*n); omega
  obtain ⟨a,h⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((i.val:ℤ)+j) (i+j : ZMod (4*n)).val (4*n)).mp (by simp)
  have e : ((i+j : ZMod (4*n)).val:ℤ) = (i.val:ℤ) + j + 4*n*a := by
    push_cast at h
    omega
  apply exp_eq_exp_iff_exists_int.mpr
  refine ⟨a*(d+2*j+2*i.val+4*n*a),?_⟩
  have g := congrArg (Int.cast (R:=ℂ)) e
  push_cast at g ⊢
  rw [g]
  field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne']
  ring

theorem translate_one :
    ∑ i, translate n 1 i = 0 := by
  have hn : 0 < n := by have := NeZero.ne (4*n); omega
  have e (i : ZMod (4*n)) : translate n 1 (i+((2*n:ℤ):ZMod (4*n))) = -translate n 1 i := by
    rw [translate_shift,← neg_one_mul,← exp_pi_mul_I,translate,translate,← exp_add]
    apply exp_eq_exp_iff_exists_int.mpr
    refine ⟨(i.val:ℤ)+n,?_⟩
    push_cast
    field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne']
    ring
  have a := Equiv.sum_comp (Equiv.addRight ((2*n:ℤ):ZMod (4*n))) (translate n 1)
  simp only [Equiv.coe_addRight,e,Finset.sum_neg_distrib] at a
  linear_combination -a/2

theorem translate_zero :
    ∑ i, translate n 0 i = I * conj (∑ i, translate n 0 i) := by
  have hn : 0 < n := by have := NeZero.ne (4*n); omega
  let w := exp (2 * (Real.pi:ℂ) * I / ↑(4*n))
  have p : IsPrimitiveRoot w (4*n) := isPrimitiveRoot_exp _ (by omega)
  have b : w^n = I := by
    dsimp [w]
    rw [← exp_nat_mul]
    refine Eq.trans ?_ exp_pi_div_two_mul_I
    congr 1
    push_cast
    field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne']
    ring
  have a : ∑ i, translate n 0 i = series (4*n) w := by
    rw [eval p.pow_eq_one,gauss]
    apply Finset.sum_congr rfl
    intro i _
    rw [translate,at_val]
    dsimp [w]
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [a,← b]
  exact even p hn

theorem translate_phase (d : ℤ) :
    ∑ i, translate n d i = I * conj (∑ i, translate n d i) := by
  have e (b j : ℤ) : ∑ i, translate n (b+2*j) i = ∑ i, translate n b i := by
    simp_rw [← translate_shift]
    exact Equiv.sum_comp (Equiv.addRight (j:ZMod (4*n))) _
  by_cases h : d%2=0
  · rw [show d = 0+2*(d/2) by omega,e]
    exact translate_zero
  rw [show d = 1+2*(d/2) by omega,e,translate_one,map_zero,mul_zero]

end CatLib.QuadraticPhase
