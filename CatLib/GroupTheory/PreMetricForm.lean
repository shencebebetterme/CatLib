/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:33:30 +08:00
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Basic.Finite.Defs

/-! # Pre-metric groups

The bicharacter b(g,h) = q(gh) / (q(g) q(h)) supplies the entries of
the pointed S-matrix. See EGNO, *Tensor Categories*, §8.13.
-/

@[expose] public section
namespace CatLib

variable {k G : Type*} [Field k] [CommGroup G]

/-- The polarization of a units-valued function `q` is the ratio of its value
on the product to its values on the two factors. -/
def polarization (q : G → kˣ) (g h : G) : kˣ := q (g * h) / (q g * q h)

/-- A pre-metric structure on a finite abelian group `G` with values in `kˣ`
is an inversion-invariant quadratic function with bicharacter polarization. -/
structure PreMetricForm (k G : Type*) [Field k] [CommGroup G] [Finite G] where
  /-- The quadratic function on the given group. -/
  q : G → kˣ
  /-- Inversion fixes the quadratic function. -/
  inv (g : G) : q g⁻¹ = q g
  /-- The symmetric polarization is multiplicative in its first variable. -/
  polar_mul (g h t : G) :
    polarization q (g * h) t = polarization q g t * polarization q h t

variable [Finite G]

/-- The radical of the bicharacter of `Q` is trivial precisely when `Q`
makes `G` a metric group. -/
def PreMetricForm.IsMetric (Q : PreMetricForm k G) : Prop :=
  ∀ g : G, (∀ h : G, polarization Q.q g h = 1) → g = 1

/-- The S-matrix of the pointed pre-modular category determined by `Q`
has bicharacter values as its entries (Example 8.13.5). -/
def PreMetricForm.pointedS (Q : PreMetricForm k G) (g h : G) : k :=
  (polarization Q.q g h : kˣ)

/-- Interchanging the two simple labels of a pointed category preserves the
S-entry because the underlying group and the scalar group commute. -/
theorem PreMetricForm.pointedS_comm (Q : PreMetricForm k G) (g h : G) :
    Q.pointedS g h = Q.pointedS h g := by
  simp only [PreMetricForm.pointedS, polarization, mul_comm g h, mul_comm (Q.q g) (Q.q h)]

end CatLib
