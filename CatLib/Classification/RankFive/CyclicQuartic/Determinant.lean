/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:30:48 +08:00
-/
module

public import CatLib.Classification.RankFive.CyclicQuartic.Products
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Detecting both signs of the alternating product

The square of the first integer is the discriminant of the two
opposite products times the Fourier square. Testing both possible
signs recovers sixteen times the product of the squared pair differences.
Multiplying by the Fourier square again must give a positive square.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.CyclicQuartic
set_option maxHeartbeats 620000

variable {u l r A C H : ℕ} {P Q x y w : ℝ}

private theorem integer_square (u : ℕ) (a : ℤ)
    (sq : (u : ℝ) = (a : ℝ)^2) : u.sqrt^2 = u := by
  apply (Nat.exists_mul_self' _).mp
  have hs : IsSquare u := Int.isSquare_natCast_iff.mp ⟨a,by rw [← pow_two]; exact_mod_cast sq⟩
  obtain ⟨z,hz⟩ := hs.exists_sq
  exact ⟨z,hz.symm⟩

namespace Opposite
variable (p : Opposite A u C H P Q x y w)
include p

private theorem admissible (det : (l : ℝ) - r = 16*x^2*y^2) : reject u l r = false := by
  have pos : 0 < 16*x^2*y^2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero p.ne)) (sq_pos_of_ne_zero p.ne')
  have lt : r < l := by exact_mod_cast (show (r : ℝ) < l by linarith only [det,pos])
  obtain ⟨z,alt⟩ := p.alt
  have sq := integer_square (u*(l-r)) (4*z) <| by
    rw [Nat.cast_mul,Nat.cast_sub lt.le,det,← p.square,Int.cast_mul,← alt]
    push_cast
    ring
  simp [reject,sq,not_le.mpr lt]

theorem determinant_test : rejectProducts A u C H = false := by
  let Y : ℕ := C^2-4*H
  let Z : ℕ := (u*Y).sqrt
  let T : ℕ := A^2+u-8*C
  let V : ℕ := 4*A^2*u+64*Y
  obtain ⟨z,hz⟩ := p.diff
  have eq : ((u*Y : ℕ) : ℝ) = (w*(P-Q))^2 := by
    rw [Nat.cast_mul,← p.square,mul_pow]
    exact congrArg ((w^2 : ℝ) * ·) p.square_formula
  have product : Z^2 = u*Y := integer_square _ z (by rw [eq,hz])
  have abs : (Z : ℝ)^2 = (w*(P-Q))^2 := by rw [← Nat.cast_pow,product,eq]
  have det : (T : ℝ)^2 + 32*A*(w*(P-Q)) - V = 16*x^2*y^2 := p.determinant
  change (decide (Z^2 ≠ u*Y) ||
    (reject u (T^2+32*A*Z) V && reject u (T^2) (V+32*A*Z))) = false
  rw [decide_eq_false (by exact not_not.mpr product),Bool.false_or]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp abs with a|a
  · have plus : reject u (T^2+32*A*Z) V = false := p.admissible <| by
      push_cast
      rw [a,det]
    rw [plus,Bool.false_and]
  · have minus : reject u (T^2) (V+32*A*Z) = false := p.admissible <| by
      push_cast
      rw [a]
      linarith only [det]
    rw [minus,Bool.and_false]

end Opposite
end CatLib.RankFive.CyclicQuartic
