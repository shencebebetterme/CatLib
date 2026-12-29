/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:29:59 +08:00
-/
module

public import CatLib.Classification.RankFive.CyclicQuartic.Cutoff

/-!
# Opposite pairs in the cyclic quartic case

Let `P,Q` be the two pair products and `x,y` the corresponding
differences. Four times the squared pair sums are `(A ± w)²`.
The formulas below bound the sum `C` and product `H` of `P,Q`, and
express the two alternating products through integral coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.CyclicQuartic
open QuarticTrace
set_option maxHeartbeats 600000

/-- Opposite pair products, differences and Fourier coefficient. -/
structure Opposite (A u C H : ℕ) (P Q x y w : ℝ) : Prop where
  pos : 0 < P
  pos' : 0 < Q
  ne : x ≠ 0
  ne' : y ≠ 0
  sum : P+Q = C
  product : P*Q = H
  square : w^2 = u
  left : ((A : ℝ)+w)^2 = 4*x^2 + 16*P
  right : ((A : ℝ)-w)^2 = 4*y^2 + 16*Q
  diff : ∃ z : ℤ, w*(P-Q) = z
  alt : ∃ z : ℤ, w*x*y = z

variable {f g r A u C H : ℕ} {P Q x y w : ℝ} {q α : Fin 4 → ℝ}

theorem Data.opposite (h : Data f g r A q α) (sq : (coeff α 2)^2 = u) :
    ∃ (C H : ℕ) (P Q x y : ℝ), C ≡ 2*r^2 [MOD g] ∧ H ≡ r^4 [MOD g] ∧
      Opposite A u C H P Q x y (coeff α 2) := by
  obtain ⟨C,hC,c⟩ := h.products
  obtain ⟨H,hH,e⟩ := h.norm
  have pos (i) : 0 < α i := h.minimum.trans_le (h.least i)
  refine ⟨C,H,α 0*α 2,α 1*α 3,α 0-α 2,α 1-α 3,c,e,
    mul_pos (pos _) (pos _),mul_pos (pos _) (pos _),
    sub_ne_zero.mpr (h.distinct.ne (by decide)),sub_ne_zero.mpr h.orient.ne',
    hC,hH,sq,?_,?_,h.diff,h.alt⟩
  · rw [← h.trace,coeff,Fin.sum_univ_four]
    ring
  · rw [← h.trace,coeff,Fin.sum_univ_four]
    ring

namespace Opposite
variable (p : Opposite A u C H P Q x y w)
include p

theorem positive : 0 < H := by
  exact_mod_cast (show (0 : ℝ) < H by rw [← p.product]; exact mul_pos p.pos p.pos')

theorem sum_bound : 8*C < A^2+u := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  rw [← p.sum,← p.square]
  linarith only [p.left,p.right,sq_pos_of_ne_zero p.ne,sq_nonneg y]

theorem square_bound : 4*H ≤ C^2 := by
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  rw [← p.sum,← p.product]
  nlinarith only [sq_nonneg (P-Q)]

theorem norm_bound (lt : u < A^2) : 256*H ≤ (A^2-u)^2 := by
  have left : 16*P ≤ ((A : ℝ)+w)^2 := by rw [p.left]; nlinarith
  have right : 16*Q ≤ ((A : ℝ)-w)^2 := by rw [p.right]; nlinarith
  have prod := mul_le_mul left right (mul_nonneg (by norm_num) p.pos'.le) (sq_nonneg _)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_sub lt.le]
  push_cast
  rw [← p.product,← p.square]
  linear_combination prod

theorem sum_formula :
    ((A^2+u-8*C : ℕ) : ℝ) = 2*(x^2+y^2) := by
  rw [Nat.cast_sub p.sum_bound.le]
  push_cast
  rw [← p.sum,← p.square]
  linarith only [p.left,p.right]

theorem square_formula :
    ((C^2-4*H : ℕ) : ℝ) = (P-Q)^2 := by
  rw [Nat.cast_sub p.square_bound]
  push_cast
  rw [← p.sum,← p.product]
  ring

theorem determinant :
    let t : ℕ := A^2+u-8*C
    let v : ℕ := 4*A^2*u+64*(C^2-4*H)
    (t : ℝ)^2 + 32*A*(w*(P-Q)) - v = 16*x^2*y^2 := by
  have e : 2*A*w - 8*(P-Q) = 2*(x^2-y^2) := by
    linarith only [p.left,p.right]
  dsimp only
  rw [p.sum_formula]
  push_cast
  rw [p.square_formula,← p.square]
  linear_combination -(2*A*w - 8*(P-Q) + 2*(x^2-y^2))*e

end Opposite
end CatLib.RankFive.CyclicQuartic
