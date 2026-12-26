/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, TensorCat.VecG.
-/
module
/-
Graded vector spaces with associator twisted by a 3-cocycle, in the matrix model.
-/
public import CatLib.GroupTheory.Cocycle3.Properties
public import CatLib.Models.GradedVec.Scalar

@[expose] public section
/-! # The category `Vec_G^ω` of graded vector spaces with twisted associator -/

universe u v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

/-! ### Degree-preserving matrices -/

/-! ### Objects -/

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-! ### The category -/

/-! ### Monomial morphisms -/

/-! ### The tensor product -/

section Tensor

theorem mat_tensorHom_apply {X₁ Y₁ X₂ Y₂ : Obj k ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁.ι × X₂.ι) (q : Y₁.ι × Y₂.ι) :
    mat (tensorHom f g) p q = mat f p.1 q.1 * mat g p.2 q.2 := rfl

end Tensor

/-! ### Additivity and linearity of the tensor product -/

/-! ### The bundle and the category `Vec_G^ω` -/

end VecG

namespace VecG

variable (k : Type u) [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

variable {k} {ω}

/-! ### Entries of the structure morphisms -/

section Entries

variable {W X Y Z : VecG k ω}

end Entries

end VecG

end CatLib.TensorCategory
