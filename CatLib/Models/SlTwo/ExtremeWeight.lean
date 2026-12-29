/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:53:47 +08:00
-/
module

public import CatLib.Models.SlTwo.Orthogonality

/-! # The extreme weight at any SU(2) level

The reflection argument for dimensions is from Ce Shen's SixPhase.
The twist calculation unifies the boson, fermion and semion cases.
-/

@[expose] public section
namespace CatLib.SlTwo

theorem qdim_reflect (k : ℕ) (j : Weight k) : qdim k j.rev = qdim k j := by
  rw [← sMatrix_zero_right,sMatrix_reflect]
  simp

theorem qdim_last (k : ℕ) : qdim k (Fin.last k) = 1 := by
  rw [show Fin.last k = (0 : Weight k).rev by ext; simp,qdim_reflect,qdim_zero]

/-- The top simple is bosonic, semionic, fermionic or anti-semionic
according to the level modulo four. -/
theorem twist_last (k : ℕ) : twist k (Fin.last k) = Complex.I ^ k := by
  rw [twist,Fin.val_last]
  have n : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : k+2 ≠ 0)
  rw [show Real.pi * Complex.I * ((k:ℂ)*(k+2))/(2*(k+2)) =
    (k:ℂ) * (Real.pi/2 * Complex.I) by field_simp,
    Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I]

theorem twist_last_fermion (n : ℕ) : twist (4*n+2) (Fin.last _) = -1 := by
  rw [twist_last,pow_add,pow_mul,Complex.I_pow_four,one_pow,one_mul,Complex.I_sq]

end CatLib.SlTwo
