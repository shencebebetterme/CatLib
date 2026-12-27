/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The inclusions of a direct sum of objects are left adjoint to the projections.
-/
public import CatLib.CategoryTheory.Bicategory.DirectSum.Family

@[expose] public section
/-! # Inclusions of a direct sum -/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

variable [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B] {J : Type} [Fintype J] {x : J → B}

namespace FamilyDirectSum

/-- Different summands of the identity are orthogonal. -/
theorem merge_comp_split (S : FamilyDirectSum x) {i j : J} (h : i ≠ j) :
    S.merge i ≫ S.split j = 0 := by
  have h0 {a b : J} (h : a ≠ b) : IsZero ((S.π a ≫ S.incl a) ≫ S.π b) :=
    (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerLeft _ (S.orth h)).of_iso (α_ _ _ _)
  refine S.eq_of_whiskerRight fun l => ?_
  by_cases hl : l = i
  · subst hl
    exact (h0 h.symm).eq_of_tgt _ _
  · exact (h0 (Ne.symm hl)).eq_of_src _ _

end FamilyDirectSum

end CategoryTheory.Bicategory
