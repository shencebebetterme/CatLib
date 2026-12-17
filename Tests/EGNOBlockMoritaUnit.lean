/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:12:01 +08:00
-/
import CatLib.TensorCategory.Module.BlockMoritaUnit

/-! The unit of the translation equivalence in EGNO 7.17.5. -/

open CategoryTheory MonoidalCategory CatLib CatLib.BlockMorita
open scoped CatLib.SerreSubcategory

noncomputable section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U : C} (u : Retract U (𝟙_ C))

example : 𝟙_ (RightExactModuleFunctor C (Column u) (Column u) k) ≅
    translate k u u (⟨U, unit_row k u, (columnUnit k u).property⟩ : Block u u) :=
  translationUnitIso k u

example (m : Column u) :
    ((translationUnitIso k u).hom.hom.hom.app m).hom = (columnIso u m).inv := rfl

#print axioms CatLib.BlockMorita.translationUnitIso
#print axioms CatLib.BlockMorita.translationUnitIso_hom_app
#print axioms CatLib.BlockMorita.translationUnitIso_inv_app
