/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:14:12 +08:00
-/
import CatLib.TensorCategory.UnitExtensionVec

/-! EGNO 4.4.2 with no rigidity or algebraic closure assumptions. -/
noncomputable section
open CatLib CategoryTheory MonoidalCategory

universe v u
variable (k : Type v) [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RingCategory k C]
    [FiniteAbelianCategory k C] [Simple (𝟙_ C)]
    (unique : ∀ (S : C) [Simple S], Nonempty (S ≅ 𝟙_ C))

example : (UnitExtension.vecEquivalence k unique).functor = UnitHom.functor k := rfl

example : (UnitExtension.vecEquivalence k unique).functor.Linear k :=
  UnitExtension.vecEquivalence_linear k unique

example : (UnitExtension.vecEquivalence k unique).functor.Monoidal :=
  UnitExtension.vecEquivalenceMonoidal k unique

include unique in
example : ∃ e : C ≌ FGModuleCat.{v} k, e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  UnitExtension.equivalentToVec k unique

#print axioms UnitExtension.sumOfUnits
#print axioms UnitExtension.vecEquivalence
#print axioms UnitExtension.vecEquivalence_linear
#print axioms UnitExtension.vecEquivalenceMonoidal
#print axioms UnitExtension.equivalentToVec
