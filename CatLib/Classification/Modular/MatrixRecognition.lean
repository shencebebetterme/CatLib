/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:29:48 +08:00
-/
module

public import CatLib.Classification.Modular.MatrixRealization
public import CatLib.Classification.Modular.DataLift
import CatLib.Modular.CategoricalDimensionQuotient

/-! # Existence and uniqueness for a given modular datum

In rank at most five the entry test is equivalent to the existence of
a categorification to which all realizations are ribbon equivalent on
the given labels. The comparison functor need not be unique.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory
universe u v
variable {I : Type*} [Fintype I] [DecidableEq I] {A : ModularDatum ℂ I}

namespace Categorification
variable {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    (Q : A.Categorification C) (R : A.Categorification D)

/-- Two realizations of the same abstract datum have canonically
identified modular data in any rank. -/
def dataEquiv : ModularDataEquiv ℂ Q.ribbon R.ribbon where
  labels := Q.indices.symm.trans R.indices
  unit := by
    let := Fintype.ofEquiv _ Q.indices
    let := Fintype.ofEquiv _ R.indices
    rw [← ModularDimension.vacuum_label Q,Equiv.trans_apply,Equiv.symm_apply_apply,
      ModularDimension.vacuum_label R]
  entry i j := by
    obtain ⟨i,rfl⟩ := Q.indices.surjective i
    obtain ⟨j,rfl⟩ := Q.indices.surjective j
    simp only [Q.sMatrix_eq,Equiv.trans_apply,Equiv.symm_apply_apply,R.sMatrix_eq]
  twist i := by
    obtain ⟨i,rfl⟩ := Q.indices.surjective i
    simp only [Q.twistScalar_eq,Equiv.trans_apply,Equiv.symm_apply_apply,R.twistScalar_eq]

/-- Uniqueness up to linear ribbon equivalence inducing the identity
on the prescribed index set. -/
theorem equivalence_on_labels (hc : Fintype.card I ≤ 5) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      TensorCategory.PreservesTwist E.equiv.functor Q.ribbon.θ R.ribbon.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.indices i) = R.indices i := by
  have h : Nat.card (SimpleClass C) ≤ 5 := by
    rw [Nat.card_congr Q.indices.symm,Nat.card_eq_fintype_card]
    exact hc
  obtain ⟨E,t,a⟩ := (Q.dataEquiv R).lifts_of_rank_le_five Q.modular h
  exact ⟨E,t,fun i => by rw [a]; exact congrArg R.indices (Q.indices.symm_apply_apply i)⟩

end Categorification

/-- The same finite test gives both existence and identification with
any realization in an independently chosen universe. -/
theorem standardEntries_iff_categorification (A : ModularDatum ℂ I)
    (hc : Fintype.card I ≤ 5) :
    StandardEntries A.vacuum A.S (fun i => (A.T i : ℂ)) ↔
      ∃ (C : Type 1) (_ : Category.{0} C) (_ : BraidedFusionCategory ℂ C)
        (Q : A.Categorification C), ∀ {D : Type u} [Category.{v} D]
          [BraidedFusionCategory ℂ D] (R : A.Categorification D),
        ∃ E : LinearBraidedEquivalence ℂ C D,
          TensorCategory.PreservesTwist E.equiv.functor Q.ribbon.θ R.ribbon.θ ∧
          ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.indices i) = R.indices i := by
  rw [← A.realizable_iff_of_card_le_five hc]
  constructor
  · rintro ⟨C,c,b,⟨Q⟩⟩
    exact ⟨C,c,b,Q,fun R => Q.equivalence_on_labels R hc⟩
  · rintro ⟨C,c,b,Q,_⟩
    exact ⟨C,c,b,⟨Q⟩⟩

end CatLib.ModularDatum
