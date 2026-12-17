/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:11:10 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahPentagonNeighbors
public import CatLib.Models.SlTwo.RacahBalance
public import CatLib.Models.SlTwo.RacahCategory

/-! # The sl₂ quantum 6j pentagon at every level

With last label `1` the Biedenharn–Elliott identity is the balanced
two-term recurrence for the symmetric quantum factorial sums. Multiplying
by the common sign and square root restores the recoupling coefficients.
The categorical generator argument then gives the identity for every
label in the alcove, including the one-object case `k = 0`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

open Racah

/-- The fundamental-weight pentagon. Both walls are included by extending
the two summands by zero. -/
theorem racahF_generatorPentagon {k : ℕ} (hk : 1 ≤ k) : GeneratorPentagon hk (racahF k) := by
  intro a b c e x p z t hab hxc hpe hcz hbz hat
  simp only [mul_assoc]
  rw [neighborSum_eq_oriented e p c z, neighbor_product hk hab hxc hpe hcz hbz hat true,
    neighbor_product hk hab hxc hpe hcz hbz hat false, center_product hk hab hxc hpe hcz hbz hat,
    ← Complex.ofReal_add, ← mul_add, ← frame_recurrence hk hab hxc hpe hcz hbz hat]
  rfl

/-- The level-truncated Biedenharn–Elliott identity for the explicit Racah matrices. -/
theorem racahF_pentagon (k : ℕ) (a b c d e x p z t : Weight k) :
    ∑ y, racahF k a b c p x y * racahF k a y d e p t * racahF k b c d t y z =
      racahF k x c d e p z * racahF k a b z e x t :=
  (racahPentagon_iff_generator k).mpr racahF_generatorPentagon a b c d e x p z t

/-- The rows of `F(a,b,c;d)` are orthonormal on allowed paths and zero elsewhere. -/
theorem racahF_rows (k : ℕ) (a b c d x y : Weight k) :
    ∑ z, racahF k a b c d x z * racahF k a b c d y z =
      if x = y ∧ ((channels k).allows a b x && (channels k).allows x c d) then 1 else 0 :=
  racahF_rows_of_pentagon k (racahF_pentagon k) a b c d x y

/-- Column orthogonality gives the reverse change of basis `Fᵀ`. -/
theorem racahF_columns (k : ℕ) (a b c d x y : Weight k) :
    ∑ z, racahF k a b c d z x * racahF k a b c d z y =
      if x = y ∧ ((channels k).allows b c x && (channels k).allows a x d) then 1 else 0 :=
  (racahDataOfPentagon k (racahF_pentagon k)).columns a b c d x y

/-- The crossing phases and the Racah matrices satisfy the hexagon at every level. -/
theorem racahF_hexagon (k : ℕ) (a b c d i j : Weight k) :
    ∑ l, racahF k a b c d i l * crossing k a l d * racahF k b c a d l j =
      crossing k a b i * racahF k b a c d i j * crossing k a c j :=
  racahF_hexagon_of_pentagon k (racahF_pentagon k) a b c d i j

end CatLib.SlTwo
