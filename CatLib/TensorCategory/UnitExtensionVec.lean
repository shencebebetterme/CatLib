/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:12:30 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.UnitExtensionsSemisimple
public import CatLib.FusionCategory.Trivialization
public import CatLib.TensorCategory.UnitSelfExtension

/-!
# A finite ring category with the unit as its unique simple

EGNO 4.4.2. When self-extensions of the unit split, a composition series
expresses each object as a finite sum of units. The functor `Hom(𝟙,−)` then
gives a linear monoidal equivalence with finite-dimensional vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitExtension
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

universe v u w

section
variable (k : Type w) [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
    [FiniteAbelianCategory k C] [Simple (𝟙_ C)]
    (unique : ∀ (S : C) [Simple S], Nonempty (S ≅ 𝟙_ C))
include k unique

/-- Theorem 4.4.1 makes the unique simple unit an additive generator. This
step only needs a multiring category, with no condition on the unit scalars. -/
theorem sumOfUnits (X : C) : IsSumOfTensorUnits X :=
  exists_iso_biproduct_of_unique_simple_of_split (𝟙_ C) unique (fun i q w h => split k i q w h)
    (LocallyFinite.finite_length (k := k)) X

end

section
variable (k : Type v) [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RingCategory k C]
    [FiniteAbelianCategory k C] [Simple (𝟙_ C)]
    (unique : ∀ (S : C) [Simple S], Nonempty (S ≅ 𝟙_ C))

/-- The equivalence with finite-dimensional vector spaces sends `X` to `Hom(𝟙,X)`. -/
def vecEquivalence : C ≌ FGModuleCat.{v} k := by
  letI := UnitHom.isEquivalence k (RingCategory.unit_scalars (k := k) (C := C))
    (sumOfUnits k unique)
  exact (UnitHom.functor (C := C) k).asEquivalence

theorem vecEquivalence_linear : (vecEquivalence k unique).functor.Linear k :=
  inferInstanceAs ((UnitHom.functor (C := C) k).Linear k)

/-- Tensoring two maps from the unit supplies the tensor comparison of the equivalence. -/
@[instance_reducible] def vecEquivalenceMonoidal : (vecEquivalence k unique).functor.Monoidal :=
  UnitHom.monoidal k (RingCategory.unit_scalars (k := k) (C := C)) (sumOfUnits k unique)

include unique in
/-- EGNO 4.4.2. The equivalence is linear and strong monoidal. -/
theorem equivalentToVec :
    ∃ e : C ≌ FGModuleCat.{v} k, e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  ⟨vecEquivalence k unique, vecEquivalence_linear k unique, ⟨vecEquivalenceMonoidal k unique⟩⟩

end
end CatLib.UnitExtension
