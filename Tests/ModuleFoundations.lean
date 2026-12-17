/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:59:09 +08:00
-/
import CatLib.FusionCategory.ModuleIndecomposable

/-! # Right-module foundations independently of condensation and center theory -/

assert_not_exists CatLib.BraidingTwist CatLib.RightModules.freeTensorIso
assert_not_exists CatLib.FusionCenter.adjointHomLinearEquiv CatLib.IsModuleFPDimension

open CategoryTheory MonoidalCategory MonObj CatLib

variable (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (A : C) [MonObj A] (M : RightModules A)

-- The two directions of the adjunction compute the actual underlying maps.
example (f : RightModules.regular A ⟶ M) :
    RightModules.regularHomLinearEquiv k A M f = η[A] ≫ f.f := by simp

example (g : 𝟙_ C ⟶ M.A) :
    ((RightModules.regularHomLinearEquiv k A M).symm g).f = (λ_ A).inv ≫ g ▷ A ≫ M.a := by
  rw [RightModules.regularHomLinearEquiv_symm_apply]

#print axioms RightModules.regularHomLinearEquiv_apply
#print axioms RightModules.regularHomLinearEquiv_symm_apply
#print axioms CatLib.LinearAdjunction.homEquiv
#print axioms CatLib.HasFiniteLength.of_measure
#print axioms CatLib.HasFiniteLength.of_faithful_exact
#print axioms CatLib.abelianOfConservativeFunctor
#print axioms CatLib.MonadAlgebras.finiteAbelian
