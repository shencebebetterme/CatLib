/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:33:18 +08:00
-/
module

public import CatLib.Models.Fibonacci.Recognition
public import CatLib.Models.RankFour.Membership
public import CatLib.FusionCategory.Deligne.ExactFactorization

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
variable {C : Type*} [CategoryTheory.Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)]
set_option backward.isDefEq.respectTransparency false

/-- A numbering matching the two distinguished generators. -/
structure SquareFactors (C : Type*) [CategoryTheory.Category.{0} C] [FusionCategory ℂ C]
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

theorem unit : P.index 0 = fusionUnitClass ℂ := by
  let i := P.index.symm (fusionUnitClass ℂ)
  have e : categoryTable ℂ P.index i 0 0 = 1 := ((categoryTable_laws ℂ P.index).1 0 0).trans (by simp)
  rw [P.table] at e
  have u : i = 0 := (by decide : ∀ j, Model.fibonacciSquared.table j 0 0 = 1 → j = 0) i e
  exact (congrArg P.index u.symm).trans (P.index.apply_symm_apply _)

theorem dual (i : Fin 4) : fusionDualClass ℂ (P.index i) = P.index i := by
  have u := fusionMultiplicity_unit ℂ (P.index i) (P.index i)
  rw [← P.unit] at u
  change (categoryTable ℂ P.index i i 0 : ℤ) = _ at u
  rw [P.table,(by decide : ∀ j, Model.fibonacciSquared.table j j 0 = 1) i] at u
  split at u
  · exact Eq.symm ‹_›
  · norm_num at u

variable (a : Fin 4) (ha : a = 1 ∨ a = 2)

def factor (ha : a = 1 ∨ a = 2) : ClosedSimpleClasses ℂ C where
  mem i := i = P.index 0 ∨ i = P.index a
  unit := Or.inl P.unit.symm
  dual i _ := by
    rename_i hi
    rcases hi with rfl|rfl <;> rw [P.dual] <;> simp
  mul i j l hi hj c := by
    obtain ⟨i,rfl⟩ := P.index.surjective i
    obtain ⟨j,rfl⟩ := P.index.surjective j
    obtain ⟨l,rfl⟩ := P.index.surjective l
    simp only [Equiv.apply_eq_iff_eq] at hi hj ⊢
    change categoryTable ℂ P.index i j l ≠ 0 at c
    rw [P.table] at c
    exact (by decide : ∀ a : Fin 4, a = 1 ∨ a = 2 → ∀ i j l, i = 0 ∨ i = a →
      j = 0 ∨ j = a → Model.fibonacciSquared.table i j l ≠ 0 → l = 0 ∨ l = a) a ha i j l hi hj c

def first := P.factor 1 (.inl rfl)
def second := P.factor 2 (.inr rfl)

theorem exact_pair : P.first.ExactFactorization P.second := by
  constructor
  · intro i
    obtain ⟨i,rfl⟩ := P.index.surjective i
    obtain ⟨j,l,hj,hl,h⟩ := (by decide : ∀ i, ∃ j l, (j = 0 ∨ j = 1) ∧
      (l = 0 ∨ l = 2) ∧ 0 < Model.fibonacciSquared.table j l i) i
    refine ⟨P.index j,P.index l,hj.imp (congrArg _) (congrArg _),
      hl.imp (congrArg _) (congrArg _),?_⟩
    change 0 < categoryTable ℂ P.index j l i
    rw [P.table]
    exact h
  · intro i hi hj
    rw [← P.unit]
    rcases hi with u|u
    · exact u
    rcases hj with t|t
    · exact t
    exact False.elim ((by decide : (1 : Fin 4) ≠ 2) (P.index.injective (u.symm.trans t)))


def numbering : Fin 2 ≃ SimpleClass (P.factor a ha).Category := by
  have ne : P.index 0 ≠ P.index a :=
    P.index.injective.ne (by rcases ha with rfl|rfl <;> decide)
  refine Equiv.trans ?_ (P.factor a ha).simpleEquiv.symm
  exact {
    toFun := fun i => if i = 0 then ⟨P.index 0,.inl rfl⟩ else ⟨P.index a,.inr rfl⟩
    invFun := fun i => if i.val = P.index 0 then 0 else 1
    left_inv := by intro i; fin_cases i <;> simp [ne.symm]
    right_inv := by
      rintro ⟨j,hj⟩
      rcases hj with rfl|rfl <;> simp [ne.symm] }

theorem factor_form (p : PivotalStructure C) :
    Fibonacci.IsForm (p.restrict (P.factor a ha).property.ι) := by
  let S := P.factor a ha
  let e := P.numbering a ha
  have v : (S.simpleEquiv (e 0)).val = P.index 0 := by
    simp [S,e,numbering]
  have w : (S.simpleEquiv (e 1)).val = P.index a := by
    simp [S,e,numbering]
  let := SimpleClass.fintype ℂ S.Category
  apply Fibonacci.recognition _ e
  · apply S.simpleEquiv.injective
    apply Subtype.ext
    rw [S.unit_label,v,P.unit]
  · intro j
    unfold categoryTable
    rw [S.multiplicity,w]
    fin_cases j
    · erw [v]
      change categoryTable ℂ P.index a a 0 = 1
      rw [P.table]
      exact (by decide : ∀ j, Model.fibonacciSquared.table j j 0 = 1) a
    · erw [w]
      change categoryTable ℂ P.index a a a = 1
      rw [P.table]
      exact (by decide : ∀ j, Model.fibonacciSquared.table j j j = 1) a

end SquareFactors

end CatLib.Fibonacci
