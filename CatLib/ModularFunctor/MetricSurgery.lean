/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:11:59 +08:00
-/
module

public import CatLib.GroupTheory.QuadraticMatrix
public import CatLib.GroupTheory.PreMetricGroup
public import CatLib.ModularFunctor.ColourWeight
public import CatLib.ModularFunctor.CharacteristicCongruence

/-! # Congruence of graded surgery sums for pre-metric groups

A matrix representing the quadratic function on the specified labels
gives the contribution of the entire labelling by a multiplicative
pairing. Substitution of monomials changes both slots of that matrix.
This gives invariance of each sector under an integral change of basis.
No choice of square roots or odd-order hypothesis is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm
open Matrix AbelianThreeCocycle ModularFunctor.GradedSurgery
open scoped Classical

variable {k L G ι κ : Type*} [Field k] [CommGroup L] [Finite L] [CommGroup G]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  {A : Matrix ι ι ℤ} (q : PreMetricForm k L)
local notation "W" => colourWeight (fun x => (q.q x : k)) (pointedS q)

/-- Evaluate the weight using any representation of the quadratic function on the tuple. -/
theorem colourWeight_eq_powerPair (ha : A.IsSymm) {x : ι → L} {B : Matrix ι ι kˣ}
    (hb : RepresentsQuadratic q.toQuadraticForm x B) :
    W A x = (↑(A.powerPair B : kˣ) : k) := by
  rw [powerPair_upper ha]
  simp only [colourWeight, rowWeight, hb.diag, hb.sym, Units.coe_prod, Units.val_mul,
    Units.val_zpow_eq_zpow_val]
  rfl

/-- A rectangular substitution preserves the weight before summing. -/
theorem colourWeight_congruence (ha : A.IsSymm) (P : Matrix ι κ ℤ) (x : κ → L) :
    W (Pᵀ * A * P) x = W A (P.powerMap x) := by
  obtain ⟨B,hb⟩ := exists_representsQuadratic q.toQuadraticForm x
  have h : (Pᵀ * A * P).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, ha.eq, Matrix.mul_assoc]
  rw [q.colourWeight_eq_powerPair h hb, q.colourWeight_eq_powerPair ha (hb.push P),
    powerPair_congr]

end CatLib.PreMetricForm

namespace CatLib.PreMetricForm
open Matrix ModularFunctor.GradedSurgery
open scoped Classical
variable {k L G ι κ : Type*} [Field k] [CommGroup L] [Fintype L] [CommGroup G]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  {A : Matrix ι ι ℤ} {P : Matrix ι κ ℤ} {Q : Matrix κ ι ℤ} (q : PreMetricForm k L)
  (d : L →* G)

/-- A fixed-degree sum in pre-metric labels. -/
def colourSector (A : Matrix ι ι ℤ) (y : ι → G) : k :=
  sector (fun x => d ∘ x) (colourWeight (fun l => (q.q l : k)) q.pointedS A) y

/-- Integral slides, reversals and relabellings preserve each transported sector. -/
theorem colourSector_congruence (ha : A.IsSymm) (hp : P * Q = 1) (hq : Q * P = 1)
    (y : κ → G) :
    q.colourSector d (Pᵀ * A * P) y = q.colourSector d A (P.powerMap y) := by
  unfold colourSector sector
  refine Fintype.sum_equiv (powerEquiv hp hq).toEquiv _ _ (fun x => ?_)
  have he : d ∘ P.powerMap x = P.powerMap y ↔ d ∘ x = y := by
    rw [powerMap_natural]
    exact (powerEquiv hp hq).injective.eq_iff
  change (if d ∘ x = y then _ else _) =
    (if d ∘ P.powerMap x = P.powerMap y then _ else _)
  simp only [he, q.colourWeight_congruence ha]
  rfl

end CatLib.PreMetricForm
