/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Direct sums of finite-dimensional comodules and the zero comodule.
-/
public import CatLib.HopfAlgebra.Comodule.Exact
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-! # Direct sums of comodules -/

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The zero comodule. -/
def zero (k : Type u) (A : Type v) [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A] :
    FDComod k A where
  carrier := PUnit
  coact := 0
  coassoc := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  counit := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- The zero comodule is a zero object of the category of comodules. -/
theorem isZero_zero : IsZero (zero k A) := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext (LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _)

end FDComod
