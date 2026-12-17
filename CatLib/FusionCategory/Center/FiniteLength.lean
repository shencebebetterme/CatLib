/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Abelian
public import CatLib.CategoryTheory.Abelian.FiniteLength

/-! # Finite length of central objects

Apply the faithful exact functor Z(C) ⥤ C to detect finite length.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CatLib

namespace CatLib.FusionCenter

-- Preserve the original names for clients of the center API.
alias finiteLength_of_measure := HasFiniteLength.of_measure
alias finiteLength_of_faithful_exact := HasFiniteLength.of_faithful_exact

end CatLib.FusionCenter

namespace CategoryTheory.Center

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C]

/-- In the center of a rigid finite abelian category, every hom is finite dimensional
and every object admits a Jordan–Hölder filtration. -/
instance : LocallyFinite k (Center C) where
  hom_finite _ _ := inferInstance
  finite_length := HasFiniteLength.of_faithful_exact k (forget C)

end CategoryTheory.Center
