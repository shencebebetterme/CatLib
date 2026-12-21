/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:06:14 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteEndofunctor
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import CatLib.TensorCategory.DoubleDualPermutation

/-! # One-sided rigidity in a finite ring category (EGNO 4.2.10)

Apply the permutation from 4.2.11 twice. The resulting endofunctor is
fully faithful by the mate correspondence and exact by 4.2.9. Comparing
projective covers over the entire permutation gives essential surjectivity,
without first choosing a power of the permutation that fixes every simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open GrothendieckRing

namespace RingCategory
variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [RingCategory k C] [FiniteAbelianCategory k C]

include k in
/-- The double dual is an equivalence before opposite-side duals have been chosen. -/
theorem doubleDual_isEquivalence : (doubleDual C).IsEquivalence := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  have := doubleDual_preservesFiniteColimits k C
  let σ := dualPermutation (C := C) k
  exact (SimpleProjectiveCovers.choose k C).isEquivalence_of_permutation k
    (doubleDual C) (σ.trans σ) fun i => ⟨doubleDualRepIso k i⟩

/-- EGNO's missing right duals are Mathlib's left duals. -/
@[instance_reducible] def leftRigidCategory : LeftRigidCategory C :=
  have := doubleDual_isEquivalence k C
  leftRigidCategoryOfDoubleDualEssSurj C

/-- Retain the given one-sided duals and adjoin the missing ones. -/
@[instance_reducible] def rigidCategory : RigidCategory C where
  toRightRigidCategory := inferInstance
  toLeftRigidCategory := leftRigidCategory k C

/-- EGNO 4.2.10. The original abelian, linear and monoidal structures,
equipped with these duals, form a tensor category. -/
theorem isTensorCategory :
    letI := rigidCategory k C
    IsTensorCategory k C := by
  let := rigidCategory k C
  exact { unit_scalars := RingCategory.unit_scalars (k := k) (C := C) }

/-- The resulting finite tensor category on the original data. -/
@[instance_reducible] def finiteTensorCategory : FiniteTensorCategory k C :=
  letI := rigidCategory k C
  have := isTensorCategory k C
  FiniteTensorCategory.ofExisting k C

end RingCategory
end CatLib
