/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:29:37 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareClasses
public import CatLib.Classification.RankFour.FibonacciSquareEtale
public import CatLib.Classification.RankTwo.FibonacciRepresentatives

/-! # The two Fibonacci squares with a proper condensation

The inverse-pair locus in the unordered twist parameters consists of
the diagonal products of Fibonacci and Yang–Lee with their reverses.
These give inequivalent braided categories and both are Witt trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

namespace Square

/-- The two tensor forms, each with its two orientations. -/
def orientedTwist : (Bool × Bool) ≃ Twist :=
  ribbonRepresentatives.trans Fibonacci.ribbon_classification.classesEquiv

theorem orientedTwist_apply (p : Bool × Bool) :
    orientedTwist p = rankTwoTwist (orientedModel p.1 p.2) := by
  rw [orientedTwist,Equiv.trans_apply,ribbonRepresentatives_apply]
  rfl

theorem opposite_twist (a b : Bool) :
    (orientedTwist (a,!b)).val = (orientedTwist (a,b)).val⁻¹ := by
  simp only [orientedTwist_apply,rankTwoTwist]
  cases b <;> simp [orientedModel,oppositeModel_twist]

def diagonalPair (a : Bool) : Sym2 Twist :=
  s(orientedTwist (a,false),orientedTwist (a,true))

theorem diagonalPair_injective : Function.Injective diagonalPair := by
  intro i j e
  simp only [diagonalPair,Sym2.eq_iff,orientedTwist.injective.eq_iff,
    Prod.mk.injEq] at e
  tauto

theorem inverse_pair (x y : Twist) :
    x.val * y.val = 1 ↔ ∃ a, s(x,y) = diagonalPair a := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,rfl⟩ := orientedTwist.surjective x
    have e : y = orientedTwist (a,!b) :=
      Subtype.ext ((eq_inv_of_mul_eq_one_right h).trans (opposite_twist a b).symm)
    refine ⟨a,?_⟩
    rw [e]
    cases b
    · rfl
    exact Sym2.eq_swap
  · rintro ⟨a,h⟩
    have e : (orientedTwist (a,false)).val * (orientedTwist (a,true)).val = 1 := by
      rw [show (orientedTwist (a,true)).val = _ from opposite_twist a false]
      exact mul_inv_cancel₀ ((orientedTwist (a,false)).property.ne_zero (by decide))
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    rwa [mul_comm]

/-- A concrete diagonal product. The true flag denotes Yang–Lee. -/
def diagonalModel (a : Bool) : RibbonModel :=
  product (orientedModel a false) (orientedModel a true)

theorem diagonal_twists (a : Bool) :
    ribbonInvariant (diagonalModel a) = diagonalPair a := by
  rw [diagonalModel,product_twists,diagonalPair,orientedTwist_apply,orientedTwist_apply]

theorem diagonal_equivalent_iff (a b : Bool) :
    IsBraidedEquivalent ℂ (diagonalModel a).C (diagonalModel b).C ↔ a = b := by
  rw [← FusionTable.BraidedRealization.braidedSetoid_iff (diagonalModel a).toBraidedRealization
    (diagonalModel b).toBraidedRealization]
  exact (braided_classification.equiv_iff _ _).trans (by
    rw [braidedInvariant_forget,braidedInvariant_forget,diagonal_twists,diagonal_twists,
      diagonalPair_injective.eq_iff])

end Square

namespace SquareFactors
open Square
variable {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (P : SquareFactors C) [BraidedCategory C] (r : RibbonStructure C)

/-- This criterion keeps the ambient category, with arbitrary object and
morphism universes. -/
theorem diagonal_iff :
    twistScalar ℂ r (P.index 3) = 1 ↔
      ∃ a, IsBraidedEquivalent ℂ C (diagonalModel a).C := by
  have criterion (a : Bool) :
      IsBraidedEquivalent ℂ C (diagonalModel a).C ↔ P.twists r = diagonalPair a := by
    let := Square.classFintype (diagonalModel a).C
    rw [P.braided_iff (factors (diagonalModel a).toRealization) r (diagonalModel a).ribbon]
    exact iff_of_eq (congrArg (P.twists r = ·) (diagonal_twists a))
  simp_rw [criterion]
  rw [P.third_twist]
  exact inverse_pair ⟨_,P.primitive r 1 (.inl rfl)⟩ ⟨_,P.primitive r 2 (.inr rfl)⟩

end SquareFactors

namespace Square

theorem diagonal_not_anisotropic (a : Bool) :
    ¬ IsCompletelyAnisotropic ℂ (diagonalModel a).C := by
  let := classFintype (diagonalModel a).C
  let P := factors (diagonalModel a).toRealization
  rw [P.completelyAnisotropic_iff (diagonalModel a).ribbon,not_not]
  exact (P.diagonal_iff (diagonalModel a).ribbon).mpr ⟨a,(isBraidedEquivalent_iff_nonempty
    ℂ _ _).mpr ⟨LinearBraidedEquivalence.refl⟩⟩

theorem diagonal_not_pointed (a : Bool) :
    ¬ IsPointedTensorCategory (C := (diagonalModel a).C) := by
  let := classFintype (diagonalModel a).C
  let P := factors (diagonalModel a).toRealization
  intro pt
  have eq := (pointed_iff_globalFPDim_eq_rank ℂ).mp pt
  rw [P.globalFPDim,← Nat.card_eq_fintype_card,Nat.card_congr P.index.symm,Nat.card_fin] at eq
  norm_num at eq
  nlinarith [Real.goldenRatio_pos]

end Square
end CatLib.Fibonacci
