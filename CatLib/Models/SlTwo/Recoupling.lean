/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:20:05 +08:00
-/
module

public import CatLib.Models.SlTwo.Crossing
public import CatLib.FusionCategory.FusionChannels.Associator

/-! # Local recoupling identities for `SU(2)ₖ`

In the reflection-symmetric gauge, reversing a fusion tree transposes its
change-of-basis matrix. Row orthogonality and one hexagon therefore suffice
for both orientations. All conditions below involve only scalars on the
finite alcove `Fin (k + 1)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

/-- Coefficients for `((a ⊗ b)ₓ ⊗ c)ᵈ → (a ⊗ (b ⊗ c)ᵧ)ᵈ` in an orthogonal
gauge. The vacuum entry uses the Frobenius–Schur indicator `(-1)^a`. -/
structure RecouplingData (k : ℕ) where
  /-- The change of basis from the left intermediate weight `x` to the right weight `y`. -/
  F : Weight k → Weight k → Weight k → Weight k → Weight k → Weight k → ℂ
  supported (a b c d x y : Weight k) : F a b c d x y ≠ 0 →
    ((channels k).allows a b x && (channels k).allows x c d &&
      (channels k).allows b c y && (channels k).allows a y d) = true
  reflection (a b c d x y : Weight k) : F a b c d x y = F c b a d y x
  rows (a b c d x y : Weight k) : ∑ z, F a b c d x z * F a b c d y z =
    if x = y ∧ ((channels k).allows a b x && (channels k).allows x c d) then 1 else 0
  triangle (a b d : Weight k) : (channels k).allows a b d → F a 0 b d a b = 1
  pentagon (a b c d e x p z t : Weight k) :
    ∑ y, F a b c p x y * F a y d e p t * F b c d t y z = F x c d e p z * F a b z e x t
  hexagon (a b c d i j : Weight k) :
    ∑ l, F a b c d i l * crossing k a l d * F b c a d l j =
      crossing k a b i * F b a c d i j * crossing k a c j
  vacuum (a : Weight k) : (qdim k a : ℂ) * F a a a a 0 0 = (-1 : ℂ) ^ a.val

namespace RecouplingData
variable {k : ℕ} (D : RecouplingData k)

/-- Reversing `a,b,c` turns row orthogonality into column orthogonality. -/
theorem columns (a b c d x y : Weight k) :
    ∑ z, D.F a b c d z x * D.F a b c d z y =
      if x = y ∧ ((channels k).allows b c x && (channels k).allows a x d) then 1 else 0 := by
  simpa only [D.reflection c b a, channels_symmetric k c b, channels_symmetric k x a]
    using D.rows c b a d x y

/-- The second hexagon follows by reflection and the symmetry `Rᶜₐᵦ = Rᶜᵦₐ`. -/
theorem hexagon_reverse (a b c d i j : Weight k) :
    ∑ l, D.F a b c d l i * crossing k l c d * D.F c a b d j l =
      crossing k b c i * D.F a c b d j i * crossing k a c j := by
  simpa only [D.reflection c b a, D.reflection b a c, D.reflection b c a, crossing_comm k c]
    using D.hexagon c b a d i j

/-- The nonzero coefficient `Fᵃₐₐₐ[0,0]` normalizes both cups for a simple line. -/
theorem vacuum_ne_zero (a : Weight k) : D.F a a a a 0 0 ≠ 0 := by
  intro hz
  have h := D.vacuum a
  rw [hz, mul_zero] at h
  exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h.symm

/-- The local coefficients determine CatLib's bidirectional recoupling system. -/
def recoupling : (channels k).Recoupling ℂ where
  F := D.F
  supported := D.supported
  rows := D.rows
  columns := D.columns
  triangle := D.triangle
  pentagon := D.pentagon

end RecouplingData
end CatLib.SlTwo
