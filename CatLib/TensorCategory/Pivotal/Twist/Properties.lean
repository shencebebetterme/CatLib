/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Pivotal.Twist.
-/
module
/-
Two-sided duals in a braided monoidal category from a twist: the braiding turns a right dual
into a left dual, and a twisting automorphism corrects it so that mates agree and the pairing
is compatible with tensor products.
-/
public import CatLib.TensorCategory.Pivotal.Twist

@[expose] public section
/-! # Two-sided duals from a braiding and a twist -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [BraidedCategory C]

/-- Let `X'` be a right dual of `X`, `tX` an automorphism of `X` and `tX'` an endomorphism of
`X'`. If the evaluation absorbs the double braiding followed by `tX' ⊗ tX`, then `tX'`, the
double braiding and the evaluation compose to the inverse of `tX` followed by the
evaluation. -/
theorem whiskerRight_comp_monodromy_comp_evaluation (X X' : C) [ExactPairing X X']
    (tX : X ≅ X) (tX' : X' ⟶ X')
    (h : (CatLib.doubleBraiding X' X).hom ≫ (tX' ⊗ₘ tX.hom) ≫ ε_ X X' = ε_ X X') :
    tX' ▷ X ≫ (CatLib.doubleBraiding X' X).hom ≫ ε_ X X' = X' ◁ tX.inv ≫ ε_ X X' := by
  have hcomm : (CatLib.doubleBraiding X' X).hom ≫ (tX' ⊗ₘ tX.hom) =
      X' ◁ tX.hom ≫ tX' ▷ X ≫ (CatLib.doubleBraiding X' X).hom := by
    rw [tensorHom_def', ← Category.assoc, CatLib.doubleBraiding_naturality_right, Category.assoc,
      ← CatLib.doubleBraiding_naturality_left]
  rw [← Category.assoc, hcomm] at h
  calc
    _ = X' ◁ (tX.inv ≫ tX.hom) ≫ tX' ▷ X ≫ (CatLib.doubleBraiding X' X).hom ≫ ε_ X X' := by
      simp
    _ = X' ◁ tX.inv ≫ ((X' ◁ tX.hom ≫ tX' ▷ X ≫ (CatLib.doubleBraiding X' X).hom) ≫ ε_ X X') := by
      simp
    _ = _ := by rw [h]

end Pivotal
