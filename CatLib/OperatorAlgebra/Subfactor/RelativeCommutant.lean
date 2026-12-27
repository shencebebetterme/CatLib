/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.Module

@[expose] public section
namespace CatLib

/-!
# Relative commutants

For star-subalgebras `S` and `R` of a star-algebra, the relative commutant `S' ∩ R` is the set of
elements of `R` that commute with every element of `S`. The higher relative commutants
`(M i)' ∩ M j` of the levels of a Jones tower are of this form.

## Main definitions

* `Subfactor.relativeCommutant S R`: the star-subalgebra `S' ∩ R`.
-/

namespace Subfactor

variable {𝕜 A : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Semiring A] [StarRing A] [Algebra 𝕜 A]
  [StarModule 𝕜 A]

/-- The relative commutant `S' ∩ R` of the star-subalgebra `S` in the star-subalgebra `R`: the
elements of `R` that commute with every element of `S`. It is a star-subalgebra. No inclusion
between `S` and `R` is asked for.

See more: chen-standard-lambda-lattices p.11
See more: jones-planar-algebras-i p.92 -/
def relativeCommutant (S R : StarSubalgebra 𝕜 A) : StarSubalgebra 𝕜 A :=
  StarSubalgebra.centralizer 𝕜 (S : Set A) ⊓ R

end Subfactor
