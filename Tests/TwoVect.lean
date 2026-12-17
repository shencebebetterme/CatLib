/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:08:18 +08:00
-/
import CatLib.TwoCategory.TwoVect
import CatLib.Models.Ising.Fusion
import CatLib.Models.Fibonacci.Fusion
import CatLib.Models.SuperVectorSpaces
import CatLib.Models.FiniteGroupRepresentations.Fusion
import CatLib.Models.RepS3.Category

/-! Regression tests for the bicategory of finite semisimple linear categories.
The equivalences in these examples forget the tensor product and braiding. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory
open TwoVect

namespace TwoVectTests

universe u v w
variable {k : Type w} [Field k] {X Y : TwoVect.{v,u} k}

example : Bicategory.Strict (TwoVect.{v,u} k) := inferInstance
example : LocallyLinear k (TwoVect.{v,u} k) := inferInstance
example : HasAdjoints (TwoVect.{v,u} k) := inferInstance
example (F : X ⟶ Y) : Bicategory.IsLeftAdjoint F := HasAdjoints.isLeftAdjoint F
example (F : X ⟶ Y) : Bicategory.IsRightAdjoint F := HasAdjoints.isRightAdjoint F
example (F G : X ⟶ Y) : FiniteDimensional k (F ⟶ G) := inferInstance
example (F : X ⥤ Y) [F.Additive] [F.Linear k] : (homOf F).obj = F := rfl

example : LocallyFiniteSemisimple ℂ (TwoVect.{0,1} ℂ) := inferInstance
example : SimpleObject (vect ℂ) := inferInstance
example : Nonempty (Bicategory.Equivalence (graded ℂ Unit) (vect ℂ)) := by
  rw [equivalent_iff_rank_eq, rank_graded, rank_vect, Nat.card_unique]

def fib := ofMultifusion ℂ Fibonacci.Category
def ising := ofMultifusion ℂ Ising.Category
def reps := ofMultifusion ℂ (FDRep ℂ RepS3.G)
def super := ofMultifusion ℂ (SVec ℂ)
def parity := ofMultifusion ℂ (FDRep ℂ SuperVectorSpaces.ParityGroup.{0})

theorem rank_fib : rank fib = 2 := by
  change rank (graded ℂ Fibonacci.Label) = 2
  rw [rank_graded, Nat.card_eq_fintype_card]
  decide

theorem rank_ising : rank ising = 3 := by
  change rank (graded ℂ (Fin 3)) = 3
  rw [rank_graded, Nat.card_fin]

theorem rank_reps : rank reps = 3 :=
  (Nat.card_congr RepS3.numbering.symm).trans (Nat.card_fin 3)

example : Nonempty (Bicategory.Equivalence ising reps) :=
  equivalent_iff_rank_eq.mpr (rank_ising.trans rank_reps.symm)

example : Nonempty (Bicategory.Equivalence super parity) :=
  equivalent_iff_rank_eq.mpr rfl

example : ¬ Nonempty (Bicategory.Equivalence fib ising) := by
  rw [equivalent_iff_rank_eq, rank_fib, rank_ising]
  decide

example : Nat.card (SimpleClass (fib ⟶ ising)) = 6 := by
  rw [rank_hom, rank_fib, rank_ising]

example : rank (tensor fib ising) = 6 := by
  rw [rank_tensor, rank_fib, rank_ising]

example : Module.finrank ℂ (End (𝟙 fib)) = 2 :=
  (finrank_endId (split_of_isAlgClosed fib ℂ)).trans rank_fib

example : letI := endRigid ising
          IsMultifusionCategory ℂ (ising ⟶ ising) :=
  end_isMultifusion ℂ ising

example : letI := endRigid (vect ℂ)
          IsFusionCategory ℂ (vect ℂ ⟶ vect ℂ) :=
  end_isFusion ℂ (vect ℂ)

end TwoVectTests

#print axioms TwoVect.bicategory
#print axioms TwoVect.strict
#print axioms TwoVect.locallyLinear
#print axioms TwoVect.finite_cells
#print axioms TwoVect.hasAdjoints
#print axioms TwoVect.tensorHomEquivalence
#print axioms TwoVect.tensorHomIso
#print axioms TwoVect.endIdEquiv
#print axioms TwoVect.evaluationEquivalence
#print axioms TwoVect.matrixEquivalence
#print axioms TwoVect.locallyFiniteSemisimple
#print axioms TwoVect.rank_hom
#print axioms TwoVect.equivalent_iff_rank_eq
#print axioms TwoVect.simple_iff_equivalent_vect
