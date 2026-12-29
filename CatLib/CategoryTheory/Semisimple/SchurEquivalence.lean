/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Adapted from CatLib.CategoryTheory.Semisimple.SchurGenerators.
-/
module

public import CatLib.CategoryTheory.Semisimple.SchurComparison

/-! # Split semisimplicity from a Schur family with finite sums -/

@[expose] public section
noncomputable section
namespace CatLib.SchurGenerators
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
variable {k I : Type u} [Field k] {H : Type*} [Category.{u} H] [Preadditive H]
    [Linear k H] [HasFiniteBiproducts H] (d : SchurGenerators k I H)

@[instance_reducible] def additiveAbelian : Abelian H :=
  abelianOfEquivalence d.comparison.functor

theorem additiveFiniteAbelian [Finite I] :
    letI := d.additiveAbelian; FiniteAbelianCategory k H := by
  let := d.additiveAbelian
  exact FiniteAbelianCategory.ofLinearEquivalence k d.comparison

theorem additiveSemisimple : letI := d.additiveAbelian; ∀ X : H, IsFiniteSemisimple X := by
  let := d.additiveAbelian
  exact isFiniteSemisimple_of_equivalence d.comparison (GradedVec.semisimple k)

theorem additiveSplit : letI := d.additiveAbelian; IsSplit k H := by
  let := d.additiveAbelian
  intro X hX
  obtain ⟨i,⟨e⟩⟩ := d.exists_iso_simple X
  exact bijective_algebraMap_end_of_iso e (d.scalars i)

theorem additiveLocallyFinite : letI := d.additiveAbelian; LocallyFinite k H := by
  let := d.additiveAbelian
  exact LocallyFinite.of_split_semisimple k d.additiveSplit d.additiveSemisimple

end CatLib.SchurGenerators
