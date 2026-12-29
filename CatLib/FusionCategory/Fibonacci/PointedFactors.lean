/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:26:01 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.RankTwoFactor
public import CatLib.FusionCategory.Fibonacci.CentralFactor
public import CatLib.FusionCategory.Grothendieck.RulesEquiv
public import CatLib.Models.RankFour.Catalog

/-! # The Fibonacci and order-two factors in the rank-four product rule

The unique nontrivial invertible (label 1) and the Fibonacci generator
(label 3) recover the two factors, even before choosing a braiding. In a
braided realization these factors necessarily centralize one another.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory RankFour
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe v w

/-- A numbering by the catalog rule, recording no additional structure. -/
structure PointedFactors (C : Type*) [CategoryTheory.Category.{v} C] [FusionCategory ℂ C] where
  index : Fin 4 ≃ SimpleClass C
  table : categoryTable ℂ index = Model.fibonacciTimesC2.table

namespace PointedFactors

/-- The nonunit in the factor with rank-two parameter zero or one. -/
def side (a : Fin 2) : Fin 4 := if a = 0 then 1 else 3

theorem side_ne (a : Fin 2) : side a ≠ 0 := by fin_cases a <;> decide

variable {C : Type*} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C] (P : PointedFactors C)

theorem unit : P.index 0 = fusionUnitClass ℂ :=
  (Model.fibonacciTimesC2.table_laws.simple_labels ℂ P.index P.table).1

theorem closed (a : Fin 2) :
    ∀ i, categoryTable ℂ P.index (side a) (side a) i ≠ 0 → i = 0 ∨ i = side a := by
  rw [P.table]
  fin_cases a <;> decide

def factor (a : Fin 2) : ClosedSimpleClasses ℂ C :=
  ClosedSimpleClasses.twoLabel ℂ P.index (side a) P.unit (P.closed a)

theorem exact_pair : (P.factor 1).ExactFactorization (P.factor 0) := by
  apply ClosedSimpleClasses.twoLabel_exact ℂ P.index _ P.unit (P.closed 1) _ (P.closed 0) (by decide)
  rw [P.table]
  decide

def labels (a : Fin 2) : Fin 2 ≃ SimpleClass (P.factor a).Category :=
  ClosedSimpleClasses.twoNumbering ℂ P.index (side a) P.unit (P.closed a) (side_ne a)

theorem label (a i : Fin 2) :
    ((P.factor a).simpleEquiv (P.labels a i)).val =
      P.index (if i = 0 then 0 else side a) :=
  ClosedSimpleClasses.twoNumbering_apply ℂ P.index _ P.unit (P.closed a) (side_ne a) i

theorem factor_table (a : Fin 2) :
    categoryTable ℂ (P.labels a) = RankTwo.table a.val := by
  funext i j l
  rw [labels,ClosedSimpleClasses.twoNumbering_table,P.table]
  exact (by decide : ∀ a i j l : Fin 2,
    Model.fibonacciTimesC2.table (if i = 0 then 0 else side a) (if j = 0 then 0 else side a)
      (if l = 0 then 0 else side a) = RankTwo.table a.val i j l) a i j l

variable {D : Type*} [CategoryTheory.Category.{w} D] [FusionCategory ℂ D] (Q : PointedFactors D)

/-- The unit and the two diagonal coefficients at a label distinguish
the four positions. -/
theorem labels_fixed (E : FusionRulesEquiv ℂ C D) (i : Fin 4) :
    E.labels (P.index i) = Q.index i := by
  let p := P.index.trans (E.labels.trans Q.index.symm)
  have m (x y z) : Model.fibonacciTimesC2.table x y z =
      Model.fibonacciTimesC2.table (p x) (p y) (p z) := by
    conv_lhs => rw [← P.table]
    unfold categoryTable
    rw [E.multiplicity]
    rw [← Q.table]
    simp only [categoryTable,p,Equiv.trans_apply,Equiv.apply_symm_apply]
  have u : p 0 = 0 := by
    simp only [p,Equiv.trans_apply,P.unit,E.unit,← Q.unit,Equiv.symm_apply_apply]
  have t : p 3 = 3 := (by decide : ∀ j : Fin 4, j ≠ 0 →
    Model.fibonacciTimesC2.table 3 3 3 = Model.fibonacciTimesC2.table j j j → j = 3)
      _ (u ▸ p.injective.ne (by decide : (3 : Fin 4) ≠ 0)) (m _ _ _)
  have d := m i i 3
  rw [t] at d
  have w := (by decide : ∀ i j : Fin 4,
    Model.fibonacciTimesC2.table i i i = Model.fibonacciTimesC2.table j j j →
    Model.fibonacciTimesC2.table i i 3 = Model.fibonacciTimesC2.table j j 3 → j = i)
      i (p i) (m i i i) d
  exact Q.index.symm_apply_eq.mp w

theorem label_iso (E : C ≌ D) [E.functor.Additive] [E.functor.Monoidal] [E.functor.Linear ℂ]
    (i : Fin 4) : Nonempty (E.functor.obj (P.index i).rep ≅ (Q.index i).rep) :=
  ⟨(SimpleClass.mapRepIso E.functor (P.index i)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep (P.labels_fixed Q (FusionRulesEquiv.ofEquivalence ℂ E) i))⟩

variable [Fintype (SimpleClass C)]

def fibonacci : Numbering (P.factor 1).Category :=
  .ofTable (P.labels 1) (P.factor_table 1)

theorem central [BraidedCategory C] :
    letI := BraidedFusionCategory.ofExisting ℂ C
    P.factor 1 ≤ (P.factor 0).centralizer := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact ClosedSimpleClasses.disjoint_fibonacci P.fibonacci P.exact_pair.2

end PointedFactors
end CatLib.Fibonacci
