/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:06:25 +08:00
-/
import CatLib.TensorCategory.Module.BlockMoritaIndecomposable

/-! The column argument in EGNO 7.17.5, with any simple unit summand. -/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits CatLib CatLib.BlockMorita
open scoped CatLib.SerreSubcategory MonoidalLeftAction

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U : C} [Simple U] (u : Retract U (𝟙_ C))

example : IsIndecomposableModuleCategory k C (Column u) :=
  column_indecomposable k u

example (X Y : Column u) (hx : ¬ IsZero X) :
    ∃ f : (Y.obj ⊗ X.objᘁ) ⊙ₗ X ⟶ Y, Epi f :=
  column_translate_epi u X Y hx

#print axioms CatLib.BlockMorita.column_evaluation_epi
#print axioms CatLib.BlockMorita.column_translate_epi
#print axioms CatLib.BlockMorita.column_indecomposable
