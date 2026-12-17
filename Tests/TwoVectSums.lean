/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:18:04 +08:00
-/
import CatLib.TwoCategory.TwoVect.Sums
import CatLib.Models.Fibonacci.Fusion
import CatLib.Models.Ising.Fusion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Finite tuples satisfy both universal properties on 1-cells and 2-cells.
The numerical tests refer to the underlying linear categories. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CatLib CatLib.TwoCategory
open TwoVect
namespace TwoVectSumTests
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {ι : Type} [Finite ι]
    (D : ι → TwoVect.{u,u+1} k) (Z : TwoVect.{u,u+1} k)

example : HasFiniteSums (TwoVect.{u,u+1} k) := hasFiniteSums
example : HasSimpleDecompositions (TwoVect.{u,u+1} k) := hasSimpleDecompositions
example : FiniteSimpleObjects (TwoVect.{u,u+1} k) := finiteSimpleObjects
example : Connected (TwoVect.{u,u+1} k) := connected
example : Generates (vect k) := vect_generates
example : DirectSum (fun _ : Fin (rank Z) => vect k) Z := decomposition Z

example : (project (projection D) Z).IsEquivalence := (directSum D).universal Z
example : (restrict (inclusion D) Z).IsEquivalence := (directSum D).couniversal Z
example (i : ι) : inclusion D i ≫ projection D i ≅ 𝟙 (D i) := (directSum D).diagonal i
example (i j : ι) (h : i ≠ j) : IsZero (inclusion D i ≫ projection D j) :=
  (directSum D).offDiagonal i j h

example (F : ∀ i, Z ⟶ D i) (i : ι) : tupleHom D F ≫ projection D i = F i := rfl

example (G : ∀ i, D i ⟶ Z) (i : ι) :
    inclusion D i ≫ (directSum D).toCoproductCocone.desc G ≅ G i :=
  (directSum D).toCoproductCocone.ιDesc G i

example (F G : Z ⟶ TwoVect.sum D)
    (w : ∀ i, F ≫ projection D i ⟶ G ≫ projection D i) :
    ∃! η : F ⟶ G, ∀ i, Bicategory.whiskerRight η (projection D i) = w i :=
  (productCone D).existsUnique_cell w

example : ¬ Generates (TwoVect.sum (fun _ : Fin 0 => vect ℂ)) := by
  rw [generates_iff_rank_pos]
  simp

def fib := ofMultifusion ℂ Fibonacci.Category
def ising := ofMultifusion ℂ Ising.Category
def pair (i : Fin 2) := if i = 0 then fib else ising

theorem rank_fib : rank fib = 2 := by
  change rank (graded ℂ Fibonacci.Label) = 2
  rw [rank_graded, Nat.card_eq_fintype_card]
  decide

theorem rank_ising : rank ising = 3 := by
  change rank (graded ℂ (Fin 3)) = 3
  rw [rank_graded, Nat.card_fin]

example : Nonempty (DirectSum (fun _ : Fin 2 => vect ℂ) fib) :=
  (copies_vect_iff _ _).mpr rank_fib

example : Nonempty (DirectSum pair (graded ℂ (Fin 5))) := by
  rw [directSum_iff_rank, Fin.sum_univ_two]
  change rank (graded ℂ (Fin 5)) = rank fib + rank ising
  rw [rank_graded, Nat.card_fin, rank_fib, rank_ising]

example : Generates ising := (generates_iff_rank_pos _).mpr (by rw [rank_ising]; decide)

end TwoVectSumTests

#print axioms ProductCone.couniversal_of_adjoints
#print axioms DirectSum.transport
#print axioms TwoVect.sum
#print axioms TwoVect.directSum
#print axioms TwoVect.hasFiniteSums
#print axioms TwoVect.directSum_iff_rank
#print axioms TwoVect.copies_vect_iff
#print axioms TwoVect.decomposition
#print axioms TwoVect.rank_of_simple_summands
#print axioms TwoVect.hasSimpleDecompositions
#print axioms TwoVect.finiteSimpleObjects
#print axioms TwoVect.connected
#print axioms TwoVect.uniqueComponent
#print axioms TwoVect.generates_iff_rank_pos
#print axioms TwoVect.vect_generates
#print axioms TwoVect.finiteSemisimple_iff_condensationComplete
