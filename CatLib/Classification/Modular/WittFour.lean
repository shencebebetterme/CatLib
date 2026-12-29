/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:31:24 +08:00
-/
module

public import CatLib.Classification.Modular.WittReduction
public import CatLib.Classification.RankFour.FibonacciSquareCondensation

/-! # The Witt-trivial braided classes at rank four

There are precisely four nonminimal braided classes. The toric code
and double semion are the pointed ones. The other two are the diagonal
products attached to the Fibonacci and Yang–Lee categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory MonoidalCategory ModularRankModel LowRankPointed TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

namespace Four
open Fibonacci.Square

def pointedLabel (b : Bool) : Label := if b then Label.doubleSemion else Label.toric

theorem pointed_rank (b : Bool) : Nat.card (SimpleClass (pointedLabel b).Model) = 4 := by
  rw [Label.rank_model]
  cases b <;> rfl

theorem pointed_nonminimal (b : Bool) : ¬ IsCompletelyAnisotropic ℂ (pointedLabel b).Model := by
  rw [(pointedLabel b).anisotropic_iff LinearBraidedEquivalence.refl]
  cases b <;> decide

def pointed (b : Bool) : Nonminimal 4 :=
  nonminimalClass (pointedLabel b).positive.modular (pointed_rank b) (pointed_nonminimal b)

theorem diagonal_rank (b : Bool) : Nat.card (SimpleClass (diagonalModel b).C) = 4 :=
  (Nat.card_congr (diagonalModel b).labels.symm).trans (Nat.card_fin _)

def diagonal (b : Bool) : Nonminimal 4 :=
  nonminimalClass (modular (diagonalModel b)) (diagonal_rank b) (diagonal_not_anisotropic b)

theorem pointed_injective : Function.Injective pointed := by
  intro a b e
  have f := (nonminimalClass_eq_iff _ _ _ _ _ _).mp e
  obtain ⟨E⟩ := (isBraidedEquivalent_iff_nonempty ℂ _ _).mp f
  have eq := ((pointedLabel a).braided_iff_eq (pointedLabel b)).mp ⟨E⟩
  exact (show Function.Injective pointedLabel from by
    intro x y
    cases x <;> cases y <;> decide) eq

theorem diagonal_injective : Function.Injective diagonal := by
  intro a b e
  exact (diagonal_equivalent_iff a b).mp ((nonminimalClass_eq_iff _ _ _ _ _ _).mp e)

theorem pointed_ne_diagonal (a b : Bool) : pointed a ≠ diagonal b := by
  intro e
  have f := (nonminimalClass_eq_iff _ _ _ _ _ _).mp e
  obtain ⟨E⟩ := (isBraidedEquivalent_iff_nonempty ℂ _ _).mp f
  exact diagonal_not_pointed b ((pointedLabel a).pointed_of_equivalence E)

theorem exhaustive (q : Nonminimal 4) : (∃ b, pointed b = q) ∨ (∃ b, diagonal b = q) := by
  rcases q with ⟨q,bad⟩
  revert bad
  refine Quotient.inductionOn q ?_
  intro P bad
  have m : P.twist.IsModular ℂ := P.modular.modular
  have rank := P.rank_eq
  have pt (b : Bool) (E : LinearBraidedEquivalence ℂ (pointedLabel b).Model P.carrier) :
      pointed b = ⟨Quotient.mk _ P,bad⟩ :=
    Subtype.ext ((braidedClassOf_eq_model (pointedLabel b).positive.modular (pointed_rank b) P).mpr
      ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩))
  rcases m.etale_classification (by omega) (by omega) with ⟨_,an⟩|⟨_,t⟩|⟨_,d|⟨e,_⟩|⟨e,h,t⟩⟩
  · exact (bad an).elim
  · exact .inl ⟨false,pt false t.some⟩
  · exact .inl ⟨true,pt true d.some⟩
  · have five : Nat.card (SimpleClass P.carrier) = 5 :=
      (Nat.card_congr e.symm).trans (Nat.card_fin _)
    omega
  · let := SimpleClass.fintype ℂ P.carrier
    let V : Fibonacci.SquareFactors P.carrier := ⟨e,h⟩
    obtain ⟨b,H⟩ := (V.diagonal_iff P.twist).mp t
    exact .inr ⟨b,Subtype.ext ((braidedClassOf_eq_model (modular (diagonalModel b))
      (diagonal_rank b) P).mpr H.symm)⟩

def nonminimalClasses : (Bool ⊕ Bool) ≃ Nonminimal 4 :=
  Equiv.ofBijective (Sum.elim pointed diagonal) (by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (pointed_injective h)
      · exact (pointed_ne_diagonal a b h).elim
      · exact (pointed_ne_diagonal b a h.symm).elim
      exact congrArg Sum.inr (diagonal_injective h)
    · intro q
      rcases exhaustive q with ⟨b,e⟩|⟨b,e⟩
      · exact ⟨.inl b,e⟩
      exact ⟨.inr b,e⟩)

theorem card_nonminimal : Nat.card (Nonminimal 4) = 4 := by
  rw [Nat.card_congr nonminimalClasses.symm,Nat.card_eq_fintype_card]
  decide

end Four
end CatLib.LowRankModular
