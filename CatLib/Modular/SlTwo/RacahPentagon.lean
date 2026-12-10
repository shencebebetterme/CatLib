module

public import CatLib.Modular.SlTwo.RacahPentagonNeighbors
public import CatLib.Modular.SlTwo.RacahBalance
public import CatLib.Modular.SlTwo.RacahCategory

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
theorem racahF_pentagon (k : ℕ) : RacahPentagon k :=
  (racahPentagon_iff_generator k).mpr racahF_generatorPentagon

/-- The crossing phases and the Racah matrices satisfy the hexagon at every level. -/
theorem racahF_hexagon (k : ℕ) (a b c d i j : Weight k) :
    ∑ l, racahF k a b c d i l * crossing k a l d * racahF k b c a d l j =
      crossing k a b i * racahF k b a c d i j * crossing k a c j :=
  racahF_hexagon_of_pentagon k (racahF_pentagon k) a b c d i j

end CatLib.SlTwo
