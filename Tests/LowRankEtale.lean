/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:38:01 +08:00
-/
import CatLib.Classification.Modular.Etale

/-! # Connected étale algebras in modular categories of ranks two through five -/

open CatLib CategoryTheory MonoidalCategory CatLib.LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

example : Nat.card (CondensableAlgebraClass ℂ Label.toric.Model) = 3 :=
  Label.toric.card_etale LinearBraidedEquivalence.refl

example : ∃! x : CondensableAlgebraClass ℂ Label.doubleSemion.Model, x ≠ ⊥ :=
  (Nat.card_eq_two_iff' ⊥).mp (Label.doubleSemion.card_etale LinearBraidedEquivalence.refl)

example : let a : Label := ⟨.kleinFour,1⟩
    IsCompletelyAnisotropic ℂ a.Model := by
  let a : Label := ⟨.kleinFour,1⟩
  exact (a.anisotropic_iff LinearBraidedEquivalence.refl).mpr rfl

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

example (E : LinearBraidedEquivalence ℂ Label.toric.Model C) :
    ∃ x y : CondensableAlgebraClass ℂ C, x ≠ ⊥ ∧ y ≠ ⊥ ∧ x ≠ y := by
  let x : Label.toric.isotropic := ⟨Klein.x, by decide +kernel⟩
  let y : Label.toric.isotropic := ⟨Klein.y, by decide +kernel⟩
  refine ⟨Label.toric.etaleEquiv E x, Label.toric.etaleEquiv E y, ?_, ?_, fun h =>
    (by decide +kernel : Klein.x ≠ Klein.y)
      (congrArg Subtype.val ((Label.toric.etaleEquiv E).injective h))⟩
  · exact mt (Label.toric.etaleEquiv_eq_bot_iff E x).mp (by decide +kernel : Klein.x ≠ 1)
  · exact mt (Label.toric.etaleEquiv_eq_bot_iff E y).mp (by decide +kernel : Klein.y ≠ 1)

example (a : Label) (E : LinearBraidedEquivalence ℂ a.Model C) (x : a.isotropic)
    {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (h : a.etaleEquiv E x = CondensableAlgebraClass.of ha) :
    ∃ j : E.equiv.functor.obj (a.line x.val) ⟶ A, j ≠ 0 :=
  ((a.etaleEquiv_eq_iff E x ha).mp h x.val).mpr (Subgroup.mem_zpowers _)

example (e : SlTwo.Weight 4 ≃ SimpleClass C) (h : categoryTable ℂ e = SlTwo.table 4) :
    ∃! x : CondensableAlgebraClass ℂ C, x ≠ ⊥ :=
  SlTwo.LevelFour.unique_proper e h

example {r : RibbonStructure C} (hm : r.IsModular ℂ) (four : Nat.card (SimpleClass C) = 4)
    {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := ha.1.1
    letI := LocalModules.braidedFusion ℂ A ha
    letI := (LocalModules.braidedFusion ℂ A ha).rigid
    IsLagrangianAlgebra ℂ A ∧ IsCompletelyAnisotropic ℂ (LocalModules A) := by
  let := ha.1.1
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  refine ⟨?_,hm.local_anisotropic_of_proper (by omega) (by omega) ha ne⟩
  rcases hm.proper_condensation (by omega) (by omega) ha ne with ⟨_,_,lag,_⟩|⟨h,_⟩
  · exact lag
  omega

example {r : RibbonStructure C} (hm : r.IsModular ℂ) (five : Nat.card (SimpleClass C) = 5)
    {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    fusionFPDim ℂ A = 2 ∧ Nat.card (SimpleClass (RightModules A)) = 4 ∧
      Nat.card (SimpleClass (LocalModules A)) = 3 := by
  have hp := RibbonStructure.isPrimeModular_of_prime_rank hm (by rw [five]; decide)
  obtain ⟨dim,⟨h,_⟩ | ⟨_,right,localRank,_⟩⟩ :=
    hp.proper_condensation (by omega) (by omega) ha ne
  · omega
  exact ⟨dim,right,localRank⟩

example {r : RibbonStructure C} (hm : r.IsModular ℂ) (rank : Nat.card (SimpleClass C) = 3) :
    Nat.card (CondensableAlgebraClass ℂ C) = 1 :=
  completelyAnisotropic_iff_card.mp (hm.anisotropic_of_rank_two_or_three (.inr rank))

#print axioms RankFive.adjoint_anisotropic
#print axioms RankTwo.completelyAnisotropic_of_nonpointed
#print axioms completelyAnisotropic_of_four_nonpointed
#print axioms SlTwo.even_anisotropic
#print axioms SlTwo.LevelFour.etale_classifiedBy_rank
#print axioms SlTwo.LevelFour.proper_model
#print axioms SlTwo.LevelFour.proper_condensation
#print axioms LowRankPointed.etale_classification
#print axioms RibbonStructure.IsPrimeModular.etale_classification
#print axioms RibbonStructure.IsPrimeModular.proper_condensation
#print axioms RibbonStructure.IsModular.anisotropic_of_rank_two_or_three
#print axioms LowRankPointed.Label.etaleEquiv_eq_iff
#print axioms Fibonacci.SquareFactors.proper_carrier
#print axioms Fibonacci.SquareFactors.proper_iso
#print axioms Fibonacci.SquareFactors.exists_lagrangian_of_twist
#print axioms Fibonacci.SquareFactors.card_etale
#print axioms RibbonStructure.IsModular.etale_classification
#print axioms RibbonStructure.IsModular.card_etale_eq_three_iff
#print axioms RibbonStructure.IsModular.card_etale_eq_two_iff
#print axioms RibbonStructure.IsModular.proper_condensation
#print axioms RibbonStructure.IsModular.condensable_le_iff
#print axioms RibbonStructure.IsModular.local_anisotropic_of_proper
