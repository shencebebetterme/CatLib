/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:40:55 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.RibbonTrace

/-! # Invariance of the ribbon monodromy trace under change of representatives -/

@[expose] public section
open CategoryTheory MonoidalCategory BraidedCategory
namespace CatLib

/-- The ribbon trace of monodromy depends only on the isomorphism classes of
the two objects. -/
theorem RibbonStructure.trace_doubleBraiding_iso {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] (r : RibbonStructure C) {X Y X' Y' : C}
    (e : X ≅ X') (f : Y ≅ Y') :
    r.trace (doubleBraiding X Y).hom = r.trace (doubleBraiding X' Y').hom := by
  have h := r.trace_conjugate ((e ⊗ᵢ f).symm) (doubleBraiding X' Y').hom
  simpa [doubleBraiding, Category.assoc] using h

end CatLib
