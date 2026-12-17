/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:10:22 +08:00
-/
import CatLib.TensorCategory.Module.BlockMoritaFaithful

/-! EGNO 7.12.9 and the indecomposability hypothesis in the erratum to 7.17.5. -/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits CatLib CatLib.BlockMorita
open scoped CatLib.SerreSubcategory MonoidalLeftAction

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    (hc : IsIndecomposableMultitensorCategory C)
include hc

example (S : ObjectProperty C) (hs : IsSerreTensorIdeal S) :
    (∀ X, S X → IsZero X) ∨ (∀ X, S X) :=
  hs.zero_or_all k hc

example {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (m : M) (nz : ¬ IsZero m) : IsFaithfulModuleCategory C M :=
  hc.faithful k m nz

example {U : C} [Simple U] (u : Retract U (𝟙_ C)) :
    IsFaithfulModuleCategory C (Column u) :=
  column_faithful k u hc

#print axioms CatLib.eq_simpleSupportIn_of_serre
#print axioms CatLib.IsSerreTensorIdeal.exists_complement
#print axioms CatLib.IsSerreTensorIdeal.zero_or_all
#print axioms CatLib.actionAnnihilator_isSerreTensorIdeal
#print axioms CatLib.IsIndecomposableMultitensorCategory.faithful
#print axioms CatLib.BlockMorita.column_faithful
