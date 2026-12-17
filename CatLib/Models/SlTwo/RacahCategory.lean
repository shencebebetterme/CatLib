/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:00:27 +08:00
-/
module

public import CatLib.Models.SlTwo.GeneratorHexagon
public import CatLib.Models.SlTwo.GeneratorPentagon
public import CatLib.Models.SlTwo.RacahHexagon
public import CatLib.Models.SlTwo.Unitary

/-! # Building the sl₂ category from the fundamental Racah identity

The two-term identity for `V₁` implies all pentagons and hence orthogonality.
The independent fundamental hexagon then propagates to all weights. This
file isolates the remaining scalar input from the categorical construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

/-- The scalar pentagon for the explicit quantum-factorial coefficients. -/
def RacahPentagon (k : ℕ) : Prop :=
  ∀ a b c d e x p z t : Weight k, ∑ y,
    racahF k a b c p x y * racahF k a y d e p t * racahF k b c d t y z =
      racahF k x c d e p z * racahF k a b z e x t

/-- In positive levels only the two neighbors of the last fusion path
need to be checked. At level zero the pentagon is automatic. -/
theorem racahPentagon_iff_generator (k : ℕ) :
    RacahPentagon k ↔ ∀ hk : 1 ≤ k, GeneratorPentagon hk (racahF k) := by
  constructor
  · intro pent hk
    apply (generatorPentagon_iff hk (racahCoefficients k)).mpr
    intro a b c e x p z t
    exact pent a b c _ e x p z t
  · intro gen
    by_cases hk : 1 ≤ k
    · exact racahF_pentagon_of_generator hk (gen hk)
    · obtain rfl : k = 0 := by omega
      exact racahF_pentagon_zero

/-- The real Racah coefficients are fixed by complex conjugation. -/
theorem racahF_real (k : ℕ) (a b c d i j : Weight k) :
    star (racahF k a b c d i j) = racahF k a b c d i j := by
  unfold racahF
  split <;> simp

/-- Assemble the orthogonal change of basis from the pentagon via the
vacuum specialization and reflection symmetry. -/
def racahRecouplingOfPentagon (k : ℕ) (pent : RacahPentagon k) :
    (channels k).Recoupling ℂ where
  F := racahF k
  supported := racahF_supported k
  rows := racahF_rows_of_pentagon k pent
  columns a b c d x y := by
    simpa only [racahF_reflect k c b a, channels_symmetric k c b, channels_symmetric k x a]
      using racahF_rows_of_pentagon k pent c b a d x y
  triangle := racahF_triangle k
  pentagon := pent

/-- The full hexagon follows from the pentagon via the unconditional
fundamental Racah hexagon and closure under tensor products and retracts. -/
theorem racahF_hexagon_of_pentagon (k : ℕ) (pent : RacahPentagon k)
    (a b c d i j : Weight k) :
    ∑ l, racahF k a b c d i l * crossing k a l d * racahF k b c a d l j =
      crossing k a b i * racahF k b a c d i j * crossing k a c j :=
  crossing_hexagon_of_generator (racahRecouplingOfPentagon k pent)
    (fun hk ↦ racahF_hexagon_one hk) a b c d i j

/-- The Racah recoupling data at level `k` from a proof of the scalar pentagon. -/
def racahDataOfPentagon (k : ℕ) (pent : RacahPentagon k) : RecouplingData k where
  F := racahF k
  supported := racahF_supported k
  reflection := racahF_reflect k
  rows := racahF_rows_of_pentagon k pent
  triangle := racahF_triangle k
  pentagon := pent
  hexagon := racahF_hexagon_of_pentagon k pent
  vacuum := racahF_vacuum k

/-- The sole input is the two-term identity with final weight `1`, when it exists. -/
def racahDataOfGenerator (k : ℕ) (gen : ∀ hk : 1 ≤ k, GeneratorPentagon hk (racahF k)) :
    RecouplingData k :=
  racahDataOfPentagon k ((racahPentagon_iff_generator k).mpr gen)

/-- The real coefficients give a unitary modular category on graded Hilbert spaces. -/
@[instance_reducible] def racahUnitaryOfGenerator (k : ℕ)
    (gen : ∀ hk : 1 ≤ k, GeneratorPentagon hk (racahF k)) :
    UMTC (racahDataOfGenerator k gen).HilbertCategory :=
  (racahDataOfGenerator k gen).unitaryModular (racahF_real k)

/-- The vacuum category `SU(2)₀` has one simple object and no nontrivial channels. -/
def LevelZero.data : RecouplingData 0 := racahDataOfPentagon 0 racahF_pentagon_zero

end CatLib.SlTwo
