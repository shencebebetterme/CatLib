/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:25:08 +08:00
-/
module

public import CatLib.Models.SlTwo.Recoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The quantum Racah formula at level `k`

All labels are twice the spin. Each triangle supplies a half-perimeter `p`
and a squared triangle factor. The four faces and three quadrilaterals bound
the single summation index. The result is real, with Frobenius–Schur sign
`(-1)^a` for the weight `a`.

See Poilblanc, Feiguin, Troyer, Ardonne and Bonderson,
[Appendix A.3](https://arxiv.org/abs/1210.5605). We truncate the summation at
`k` because the numerator `[z+1]!` vanishes for `k < z`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

/-- Symmetric quantum integer `[n] = sin(nπ/(k+2)) / sin(π/(k+2))`. -/
def qNumber (k n : ℕ) : ℝ :=
  Real.sin (Real.pi * n / ((k : ℝ) + 2)) / Real.sin (Real.pi / ((k : ℝ) + 2))

/-- The quantum factorial `[n]! = ∏ j < n, [j+1]`. -/
def qFactorial (k n : ℕ) : ℝ := ∏ j ∈ Finset.range n, qNumber k (j+1)

@[simp] theorem qFactorial_zero (k : ℕ) : qFactorial k 0 = 1 := by simp [qFactorial]

theorem qNumber_succ (k : ℕ) (a : Weight k) : qNumber k (a.val + 1) = qdim k a := by
  simp [qNumber, qdim_eq_div_sin]

theorem qFactorial_step (k n : ℕ) :
    qFactorial k (n+1) = qFactorial k n * qNumber k (n+1) := by
  rw [qFactorial, Finset.prod_range_succ, qFactorial]

theorem qFactorial_succ (k : ℕ) (a : Weight k) :
    qFactorial k (a.val + 1) = qFactorial k a.val * qdim k a := by
  rw [qFactorial_step,qNumber_succ]

theorem qFactorial_pos (k n : ℕ) (hn : n ≤ k+1) : 0 < qFactorial k n := by
  apply Finset.prod_pos
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [qNumber_succ k (⟨j, by omega⟩ : Weight k)]
  exact qdim_pos k _

theorem qFactorial_eq_zero (k n : ℕ) (hn : k+2 ≤ n) : qFactorial k n = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (show k+1 < n by omega))
  have h : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [qNumber, show ((k+1+1 : ℕ) : ℝ) = (k:ℝ)+2 by push_cast; ring,
    mul_div_cancel_right₀ _ h, Real.sin_pi, zero_div]

namespace Racah

/-- Squared triangle factor `Δ(a,b,c)²` with half-perimeter `p = (a+b+c)/2`. -/
def deltaSq (k a b c : ℕ) : ℝ :=
  let p := (a+b+c)/2
  qFactorial k (p-a) * qFactorial k (p-b) * qFactorial k (p-c) / qFactorial k (p+1)

/-- The alternating Racah sum. The four `p`'s and three `q`'s are half-perimeters
of triangular and quadrilateral cycles, respectively. -/
def alternating (k p₁ p₂ p₃ p₄ q₁ q₂ q₃ : ℕ) : ℝ :=
  ∑ z ∈ Finset.Icc (max (max p₁ p₂) (max p₃ p₄)) (min k (min q₁ (min q₂ q₃))),
    (-1 : ℝ)^z * qFactorial k (z+1) /
      (qFactorial k (z-p₁) * qFactorial k (z-p₂) * qFactorial k (z-p₃) *
       qFactorial k (z-p₄) * qFactorial k (q₁-z) * qFactorial k (q₂-z) * qFactorial k (q₃-z))

/-- The normalized recoupling coefficient on two admissible paths, before
extension by zero. Its prefactor is `(-1)^((a+b+c+d)/2) * √([x+1][y+1])`. -/
def entry (k a b c d x y : ℕ) : ℝ :=
  (-1 : ℝ)^((a+b+c+d)/2) *
    Real.sqrt (qNumber k (x+1) * qNumber k (y+1) *
      deltaSq k a b x * deltaSq k x c d * deltaSq k b c y * deltaSq k a y d) *
    alternating k ((a+b+x)/2) ((x+c+d)/2) ((b+c+y)/2) ((a+y+d)/2)
      ((a+b+c+d)/2) ((a+x+c+y)/2) ((b+x+d+y)/2)

theorem deltaSq_swap (k a b c : ℕ) : deltaSq k a b c = deltaSq k b a c := by
  unfold deltaSq
  rw [Nat.add_comm a b]
  dsimp
  rw [mul_comm (qFactorial k (_ - a))]

theorem deltaSq_reflect (k a b c : ℕ) : deltaSq k a b c = deltaSq k c b a := by
  unfold deltaSq
  rw [show a+b+c = c+b+a by omega]
  dsimp
  congr 1
  ac_rfl

theorem alternating_reflect (k p₁ p₂ p₃ p₄ q₁ q₂ q₃ : ℕ) :
    alternating k p₁ p₂ p₃ p₄ q₁ q₂ q₃ = alternating k p₃ p₄ p₁ p₂ q₁ q₂ q₃ := by
  unfold alternating
  rw [max_comm (max p₁ p₂)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ac_rfl

/-- Reversing the input order transposes the recoupling matrix. -/
theorem entry_reflect (k a b c d x y : ℕ) : entry k a b c d x y = entry k c b a d y x := by
  unfold entry
  rw [show c+b+a+d = a+b+c+d by omega, show c+b+y = b+c+y by omega,
    show y+a+d = a+y+d by omega, show b+a+x = a+b+x by omega,
    show c+x+d = x+c+d by omega, show c+y+a+x = a+x+c+y by omega,
    show b+y+d+x = b+x+d+y by omega, alternating_reflect,
    deltaSq_swap k c b y, deltaSq_swap k y a d, deltaSq_swap k b a x, deltaSq_swap k c x d]
  congr 3
  ac_rfl

end Racah

/-- The quantum `6j` change of basis, extended by zero outside the two fusion trees. -/
def racahF (k : ℕ) (a b c d x y : Weight k) : ℂ :=
  if ((channels k).allows a b x && (channels k).allows x c d &&
      (channels k).allows b c y && (channels k).allows a y d) then
    (Racah.entry k a b c d x y : ℂ)
  else 0

theorem racahF_supported (k : ℕ) (a b c d x y : Weight k) (h : racahF k a b c d x y ≠ 0) :
    ((channels k).allows a b x && (channels k).allows x c d &&
      (channels k).allows b c y && (channels k).allows a y d) = true := by
  unfold racahF at h
  split at h
  · assumption
  · contradiction

theorem racahF_reflect (k : ℕ) (a b c d x y : Weight k) :
    racahF k a b c d x y = racahF k c b a d y x := by
  unfold racahF
  rw [Racah.entry_reflect, channels_symmetric k c b, channels_symmetric k y a,
    channels_symmetric k b a, channels_symmetric k c x]
  simp only [Bool.and_eq_true, and_assoc, and_comm, and_left_comm]

end CatLib.SlTwo
