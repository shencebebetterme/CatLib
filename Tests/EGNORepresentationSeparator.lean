/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:27:05 +08:00
-/
import CatLib.Models.FiniteGroupRepresentations.ModuleSeparator

/-! Tests of the arbitrary-characteristic part of EGNO 7.12.20. -/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.FiniteGroupRepresentations
open scoped MonoidalLeftAction

universe u w
variable (k G : Type u) [Field k] [Group G] [Finite G]

noncomputable example : FiniteTensorCategory k (FDRep k G) := finiteTensorCategory k G
example : Projective (functionAlgebra k G).X := projective_functions k G
example : IsSeparator (functionAlgebra k G).X := isSeparator_functions k G

variable {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]
  [FiniteAbelianCategory k M]
local notation "A" => Mon.X (functionAlgebra k G)

example (ex : IsExactModuleAction (FDRep k G) M)
    (ind : IsIndecomposableModuleCategory k (FDRep k G) M)
    (nz : ∃ m : M, ¬ IsZero m)
    (spans : ∀ (S : LeftActionModules M (A)) (V : FDRep k G),
      ∃ (ι : Type u) (_ : Fintype ι) (c : ι → (S.A ⟶ V ⊙ₗ S.A)) (r : ι → (V ⊙ₗ S.A ⟶ S.A)),
        ∑ i, r i ≫ c i = 𝟙 _) :
    ∃ S : LeftActionModules M (A), Simple S ∧ Projective S.A ∧ IsSeparator S.A :=
  FiniteGroupRepresentations.exists_projective_separator k G ex ind nz spans

#print axioms CatLib.FiniteGroupRepresentations.projective_functions
#print axioms CatLib.FiniteGroupRepresentations.isSeparator_functions
#print axioms CatLib.FiniteGroupRepresentations.finiteTensorCategory
#print axioms CatLib.LeftActionModules.projective_carrier
#print axioms CatLib.IsIndecomposableModuleCategory.isSeparator_of_translate
#print axioms CatLib.FiniteGroupRepresentations.exists_simple_actionModule
#print axioms CatLib.FiniteGroupRepresentations.exists_projective_separator
