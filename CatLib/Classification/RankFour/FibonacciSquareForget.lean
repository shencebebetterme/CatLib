/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:48:08 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareClasses
public import CatLib.Classification.UnorderedPairFibers

/-! # Forgetting braidings on squares of Fibonacci categories

A mixed tensor class has four braided lifts. For equal tensor factors
the two mixed orientations agree after exchanging the factors, leaving
three braided lifts. A braided lift has exactly one ribbon class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Square
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts classFintype
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem dimensionOfTwist_fiber (d : Dimension) :
    Nat.card {t : Twist // dimensionOfTwist t = d} = 2 := by
  let T := Fibonacci.tensor_classification.classesEquiv
  let B := Fibonacci.braided_classification.classesEquiv
  let e : {p : Quotient Fibonacci.braidedRel // Fibonacci.forgetBraiding p = T.symm d} ≃
      {t : Twist // dimensionOfTwist t = d} :=
    B.subtypeEquiv (fun p => by
      rw [T.eq_symm_apply]
      induction p using Quotient.inductionOn with
      | _ M =>
        have eq : T (Fibonacci.forgetBraiding (Quotient.mk Fibonacci.braidedRel M)) =
            dimensionOfTwist (B (Quotient.mk Fibonacci.braidedRel M)) :=
          Subtype.ext ((numbering M.toRealization).globalDim_of_twist (Fibonacci.canonicalRibbon M))
        rw [eq])
  exact (Nat.card_congr e.symm).trans (Fibonacci.card_braided_fiber _)

/-- In the unordered-pair classification forgetting a ribbon preserves both labels. -/
def forgetRibbon : Quotient ribbonRel ≃ Quotient braidedRel :=
  ribbonClasses.trans braidedClasses.symm

@[simp] theorem forgetRibbon_mk (M : RibbonModel) :
    forgetRibbon (Quotient.mk ribbonRel M) = Quotient.mk braidedRel M.toBraidedRealization :=
  braidedClasses.symm_apply_eq.mpr (braidedInvariant_forget M).symm

/-- Replace each primitive root by the dimension of its underlying tensor form. -/
abbrev forgetBraiding : Quotient braidedRel → Quotient tensorRel :=
  FusionTable.BraidedRealization.forgetBraiding ℂ RankFour.Model.fibonacciSquared.table_laws

theorem forgetBraiding_labels (p : Quotient braidedRel) :
    tensorClasses (forgetBraiding p) = (braidedClasses p).map dimensionOfTwist := by
  induction p using Quotient.inductionOn with
  | _ M => exact dimensions_twists (factors M.toRealization) (canonicalRibbon M)

theorem forgetBraiding_surjective : Function.Surjective forgetBraiding := by
  intro q
  obtain ⟨A,B,e⟩ := realize_dimensions (tensorClasses q)
  refine ⟨Quotient.mk braidedRel (product A B).toBraidedRealization,?_⟩
  exact tensorClasses.injective e

/-- The two equal-factor classes have three lifts each, the mixed class has four. -/
theorem card_braided_fiber (q : Quotient tensorRel) :
    Nat.card {p : Quotient braidedRel // forgetBraiding p = q} =
      if (tensorClasses q).IsDiag then 3 else 4 := by
  let e : {p : Quotient braidedRel // forgetBraiding p = q} ≃
      {t : Sym2 Twist // t.map dimensionOfTwist = tensorClasses q} :=
    braidedClasses.subtypeEquiv (fun p => by
      rw [← tensorClasses.injective.eq_iff,forgetBraiding_labels])
  rw [Nat.card_congr e,card_unordered_pair_fiber _ dimensionOfTwist_fiber]
  rfl

end CatLib.Fibonacci.Square
