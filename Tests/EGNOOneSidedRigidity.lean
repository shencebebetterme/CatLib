/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:08:16 +08:00
-/
import CatLib.TensorCategory.OneSidedRigidity

/-! EGNO 4.2.10, starting with just Mathlib right duals. -/

open CategoryTheory CatLib
noncomputable section

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
    [RingCategory k C] [FiniteAbelianCategory k C]

include k in
example : (doubleDual C).EssSurj :=
  (RingCategory.doubleDual_isEquivalence k C).essSurj

example : LeftRigidCategory C := RingCategory.leftRigidCategory k C

example : letI := RingCategory.rigidCategory k C
    IsTensorCategory k C := RingCategory.isTensorCategory k C

example : FiniteTensorCategory k C := RingCategory.finiteTensorCategory k C

#print axioms GrothendieckRing.doubleDualRepIso
#print axioms SimpleProjectiveCovers.isEquivalence_of_permutation
#print axioms RingCategory.doubleDual_isEquivalence
#print axioms RingCategory.leftRigidCategory
#print axioms RingCategory.rigidCategory
#print axioms RingCategory.isTensorCategory
#print axioms RingCategory.finiteTensorCategory
