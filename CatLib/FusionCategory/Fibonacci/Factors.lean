/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:33:18 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciRule
public import CatLib.Models.RankFour.Membership
public import CatLib.FusionCategory.Deligne.ExactFactorization
public import CatLib.FusionCategory.Deligne.RankTwoFactor

/-! # The internal exact factorization of the Fibonacci square -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
open RankFour
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)]
set_option backward.isDefEq.respectTransparency false

/-- A numbering matching the two distinguished generators. -/
structure SquareFactors (C : Type*) [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] where
  index : Fin 4 ≃ SimpleClass C
  table : categoryTable ℂ index = Model.fibonacciSquared.table

namespace SquareFactors

theorem of_model (h : Model.fibonacciSquared.Represents C) : Nonempty (SquareFactors C) := by
  obtain ⟨Q⟩ := h
  let e : Fin 4 ≃ SimpleClass C := Q.indices
  obtain ⟨s,f⟩ := (Model.represents_iff _ e).mp ⟨Q⟩
  exact ⟨⟨s.trans e,funext fun i => funext fun j => funext fun l => (f i j l).symm⟩⟩

variable (P : SquareFactors C)

theorem unit : P.index 0 = fusionUnitClass ℂ :=
  (Model.fibonacciSquared.table_laws.simple_labels ℂ P.index P.table).1

theorem dual (i : Fin 4) : fusionDualClass ℂ (P.index i) = P.index i :=
  ((Model.fibonacciSquared.table_laws.simple_labels ℂ P.index P.table).2 i).symm

include P in
theorem uniquePivot : Subsingleton (PivotalStructure C) :=
  unique_pivot P.index (by rw [P.table]; decide)

variable (a : Fin 4) (ha : a = 1 ∨ a = 2)

theorem closed (ha : a = 1 ∨ a = 2) :
    ∀ i, categoryTable ℂ P.index a a i ≠ 0 → i = 0 ∨ i = a := by
  rw [P.table]
  rcases ha with rfl|rfl <;> decide

def factor (ha : a = 1 ∨ a = 2) : ClosedSimpleClasses ℂ C :=
  ClosedSimpleClasses.twoLabel ℂ P.index a P.unit (P.closed a ha)

def first := P.factor 1 (.inl rfl)
def second := P.factor 2 (.inr rfl)

theorem exact_pair : P.first.ExactFactorization P.second := by
  apply ClosedSimpleClasses.twoLabel_exact ℂ P.index 1 P.unit (P.closed 1 (.inl rfl))
    2 (P.closed 2 (.inr rfl)) (by decide)
  rw [P.table]
  decide

theorem ne_zero (ha : a = 1 ∨ a = 2) : a ≠ 0 := by rcases ha with rfl|rfl <;> decide

def numbering : Fin 2 ≃ SimpleClass (P.factor a ha).Category :=
  ClosedSimpleClasses.twoNumbering ℂ P.index a P.unit (P.closed a ha) (ne_zero a ha)

/-- Both internal factors carry the Fibonacci rule, without any pivot. -/
def fibonacci : Numbering (P.factor a ha).Category :=
  .ofTable (P.numbering a ha) (by
    funext i j l
    rw [numbering,ClosedSimpleClasses.twoNumbering_table,P.table]
    exact (by decide : ∀ a : Fin 4, a = 1 ∨ a = 2 → ∀ i j l : Fin 2,
      Model.fibonacciSquared.table (if i = 0 then 0 else a) (if j = 0 then 0 else a)
        (if l = 0 then 0 else a) = RankTwo.table 1 i j l) a ha i j l)

theorem generator :
    ((P.factor a ha).simpleEquiv ((P.fibonacci a ha).label 1)).val = P.index a :=
  ClosedSimpleClasses.twoNumbering_apply ℂ P.index a P.unit (P.closed a ha) (ne_zero a ha) 1

end SquareFactors

/-- The corresponding forms when the category has a chosen pivot. -/
theorem SquareFactors.factor_form {D : Type*} [CategoryTheory.Category.{0} D] [FusionCategory ℂ D]
    [Fintype (SimpleClass D)] (P : SquareFactors D) (a : Fin 4) (ha : a = 1 ∨ a = 2)
    (p : PivotalStructure D) :
    Fibonacci.IsForm (p.restrict (P.factor a ha).property.ι) := by
  let N := P.fibonacci a ha
  let := SimpleClass.fintype ℂ (P.factor a ha).Category
  exact Fibonacci.recognition _ N.label N.unit N.square

end CatLib.Fibonacci
