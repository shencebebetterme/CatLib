/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Direct sums of 1-morphisms of a linear 2-category are preserved by composition.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.Basic

@[expose] public section
/-! # Direct sums of 1-morphisms and composition -/

namespace CategoryTheory

open Limits

universe w w' v u

namespace Bicategory

variable {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [CatLib.TwoCategory.LocallyAdditive B]

/-- Horizontal composition preserves a finite biproduct of 1-cells. -/
theorem exists_bicone_comp_comp {J : Type*} [Fintype J] {a b c d : B} (e : a ⟶ b) (g : c ⟶ d)
    {F : J → (b ⟶ c)} {t : Bicone F} (ht : t.IsBilimit) :
    ∃ t' : Bicone fun j => e ≫ F j ≫ g, Nonempty t'.IsBilimit ∧ t'.pt = e ≫ t.pt ≫ g := by
  let F := postcomp b g ⋙ precomp d e
  refine ⟨F.mapBicone t, ⟨isBilimitOfTotal (F.mapBicone t) ?_⟩, rfl⟩
  change ∑ j, F.map (t.π j) ≫ F.map (t.ι j) = 𝟙 (F.obj t.pt)
  simp only [← F.map_comp]
  rw [← F.map_sum, IsBilimit.total ht, F.map_id]

end Bicategory

end CategoryTheory
