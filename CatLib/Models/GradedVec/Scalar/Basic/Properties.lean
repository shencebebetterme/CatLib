/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.VecG.Basic.
-/
module
/-
Graded vector spaces in the matrix model: entries of the matrices of morphisms.
-/
public import CatLib.Models.GradedVec.Scalar.Basic
public import CatLib.Models.GradedVec.Scalar.Properties

@[expose] public section
/-! # Matrix entries of morphisms of `Vec_G^ω` -/

universe u v

open CategoryTheory

namespace CatLib.TensorCategory

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {X Y : VecG k ω}

theorem deg_eq_of_mat_ne_zero (f : X ⟶ Y) {i : X.ι} {j : Y.ι} (h : mat f i j ≠ 0) :
    X.deg i = Y.deg j := by
  by_contra hne
  exact h (mat_eq_zero f hne)

theorem mat_id_apply_ne (X : VecG k ω) {i j : X.ι} (h : i ≠ j) : mat (𝟙 X) i j = 0 :=
  Matrix.one_apply_ne h

@[simp]
theorem mat_add_apply (f g : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    mat (f + g) i j = mat f i j + mat g i j := rfl

@[simp]
theorem mat_sub_apply (f g : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    mat (f - g) i j = mat f i j - mat g i j := rfl

end VecG

end CatLib.TensorCategory
