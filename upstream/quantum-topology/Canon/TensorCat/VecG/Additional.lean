/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.TensorCat.VecG.
-/
module
/-
Graded vector spaces with associator twisted by a 3-cocycle, in the matrix model.
-/
public import Canon.GroupCohomology.Cocycle3.Additional
public import Canon.TensorCat.VecG

@[expose] public section
/-! # The category `Vec_G^ω` of graded vector spaces with twisted associator -/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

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

theorem mat_associator_hom (X Y Z : VecG k ω) (p : (X.ι × Y.ι) × Z.ι)
    (q : X.ι × Y.ι × Z.ι) :
    mat (α_ X Y Z).hom p q =
      if (p.1.1, p.1.2, p.2) = q then (ω.1 (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2) : k)
      else 0 := rfl

theorem mat_associator_inv (X Y Z : VecG k ω) (p : X.ι × Y.ι × Z.ι)
    (q : (X.ι × Y.ι) × Z.ι) :
    mat (α_ X Y Z).inv p q =
      if ((p.1, p.2.1), p.2.2) = q then
        (((ω.1 (X.deg p.1) (Y.deg p.2.1) (Z.deg p.2.2))⁻¹ : kˣ) : k)
      else 0 := rfl

theorem mat_leftUnitor_hom (X : VecG k ω) (p : PUnit × X.ι) (i : X.ι) :
    mat (λ_ X).hom p i = if p.2 = i then (((ω.1 1 1 (X.deg p.2))⁻¹ : kˣ) : k) else 0 := rfl

theorem mat_rightUnitor_hom (X : VecG k ω) (p : X.ι × PUnit) (i : X.ι) :
    mat (ρ_ X).hom p i = if p.1 = i then (ω.1 (X.deg p.1) 1 1 : k) else 0 := rfl

theorem mat_comp_leftUnitor_hom (X : VecG k ω) (f : W ⟶ 𝟙_ (VecG k ω) ⊗ X) (w : W.ι)
    (i : X.ι) :
    mat (f ≫ (λ_ X).hom) w i =
      mat f w (PUnit.unit, i) * (((ω.1 1 1 (X.deg i))⁻¹ : kˣ) : k) := by
  rw [leftUnitor_hom_eq, mat_comp_mono]
  rfl

theorem mat_rightUnitor_inv_comp (X : VecG k ω) (f : X ⊗ 𝟙_ (VecG k ω) ⟶ W) (i : X.ι)
    (w : W.ι) :
    mat ((ρ_ X).inv ≫ f) i w =
      (((ω.1 (X.deg i) 1 1)⁻¹ : kˣ) : k) * mat f (i, PUnit.unit) w := by
  rw [rightUnitor_inv_eq, mat_mono_comp]
  rfl

end Entries

end VecG

end TensorCat
