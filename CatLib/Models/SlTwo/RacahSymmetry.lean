/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:42:47 +08:00
-/
module

public import CatLib.Models.SlTwo.Racah
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Tetrahedral symmetry with one pair of opposite edges exchanged

The reflection `(b,y) ↔ (u,d)` of the Racah tetrahedron interchanges two
face half-perimeters and two quadrilateral half-perimeters. The alternating
sum is unchanged. The dimension factors and Frobenius–Schur signs are
absorbed by the vacuum coefficients attached to the two matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

/-- The three labels of an allowed triangle can be read in reverse order. -/
theorem channels_reflect (k : ℕ) (a b c : Weight k) :
    (channels k).allows a b c = (channels k).allows c b a := by
  simp only [channels, decide_eq_decide, fusion_eq_one_iff]
  rw [show c.val + b.val + a.val = a.val + b.val + c.val by omega]
  constructor <;> rintro ⟨h, e, p, q, r⟩ <;> exact ⟨h, e, by omega, by omega, by omega⟩

namespace Racah

/-- Exchange the first and fourth faces and the first two quadrilaterals. -/
theorem alternating_swap (k p₁ p₂ p₃ p₄ q₁ q₂ q₃ : ℕ) :
    alternating k p₁ p₂ p₃ p₄ q₁ q₂ q₃ = alternating k p₄ p₂ p₃ p₁ q₂ q₁ q₃ := by
  unfold alternating
  rw [show max (max p₁ p₂) (max p₃ p₄) = max (max p₄ p₂) (max p₃ p₁) by omega,
    show min q₁ (min q₂ q₃) = min q₂ (min q₁ q₃) by omega]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  ac_rfl

variable {k : ℕ}

private theorem weighted_radical {B C U D Y : ℝ}
    (hb : 0 < B) (hc : 0 < C) (hu : 0 < U) (hd : 0 < D) (hy : 0 < Y) (p q r s : ℝ) :
    Real.sqrt (D * B * s * q * r * p) * Real.sqrt (U / (B * C)) =
      Real.sqrt (Y * U * p * q * r * s) * Real.sqrt (D / (Y * C)) := by
  rw [← Real.sqrt_mul' _ (by positivity), ← Real.sqrt_mul' _ (by positivity)]
  congr 1
  field_simp

private theorem weighted_sign (i j : ℕ) (x y z : ℝ) :
    (-1 : ℝ)^i * x * z * ((-1)^j * y) = (-1)^(i+j) * (x*y) * z := by
  rw [pow_add]
  ring

/-- Multiply each tetrahedral entry by the signed dimension ratio from
its cap. The two products agree, including the choice of sign. -/
theorem entry_cap_symmetry (a b c d y u : Weight k)
    (hu : (channels k).allows b c u) (hd : (channels k).allows y c d) :
    entry k a u c y d b *
        ((-1 : ℝ)^((b.val + c.val - u.val) / 2) * Real.sqrt (qdim k u / (qdim k b * qdim k c))) =
      entry k a b c d y u *
        ((-1 : ℝ)^((y.val + c.val - d.val) / 2) * Real.sqrt (qdim k d / (qdim k y * qdim k c))) := by
  have sign : (a.val + u.val + c.val + y.val) / 2 + (b.val + c.val - u.val) / 2 =
      (a.val + b.val + c.val + d.val) / 2 + (y.val + c.val - d.val) / 2 := by
    rw [allows_iff, fusion_eq_one_iff] at hu hd
    obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hu
    obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hd
    omega
  unfold entry
  rw [weighted_sign, weighted_sign, sign, qNumber_succ, qNumber_succ, qNumber_succ, qNumber_succ,
    deltaSq_reflect k d c y, deltaSq_reflect k u c b,
    weighted_radical (qdim_pos k b) (qdim_pos k c) (qdim_pos k u) (qdim_pos k d) (qdim_pos k y),
    alternating_swap,
    show d.val+c.val+y.val = y.val+c.val+d.val by omega,
    show u.val+c.val+b.val = b.val+c.val+u.val by omega,
    show a.val+d.val+c.val+b.val = a.val+b.val+c.val+d.val by omega,
    show a.val+u.val+c.val+y.val = a.val+y.val+c.val+u.val by omega,
    show u.val+d.val+y.val+b.val = b.val+y.val+d.val+u.val by omega]

end Racah
end CatLib.SlTwo
