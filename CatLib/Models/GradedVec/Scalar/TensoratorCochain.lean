/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces in the matrix model: a tensorator between the categories of two cocycles
gives a 2-cochain.
-/
public import CatLib.Models.GradedVec.Scalar.Properties

@[expose] public section
/-! # The 2-cochain of a tensorator between two categories `Vec_G^ω` -/

namespace CatLib.TensorCategory

namespace VecG

universe u v

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω ω' : groupCohomology.mulCocycles₃ G kˣ}

/-- The matrix entry of a composite through an object with one basis vector. -/
theorem mat_comp_of_forall_eq {X Y Z : VecG k ω} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι)
    (l : Z.ι) (j : Y.ι) (hj : ∀ j' : Y.ι, j' = j) :
    mat (f ≫ g) i l = mat f i j * mat g j l := by
  rw [mat_comp_apply, Finset.sum_eq_single j]
  · intro j' _ h
    exact absurd (hj j') h
  · intro h
    exact absurd (Finset.mem_univ j) h

end VecG

end CatLib.TensorCategory
