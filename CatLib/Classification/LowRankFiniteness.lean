/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:20:18 +08:00
-/
module

public import CatLib.Classification.Categorifications
public import CatLib.Classification.RankFour.Classification
public import CatLib.Classification.RankFive.Classification
public import CatLib.FusionCategory.Finiteness.SmallRank
public import CatLib.FusionCategory.Grading.PrimePowerTransfer

/-! # Tensor finiteness in ranks one through five

The sharp multiplicity and global dimension bounds come from different
ranks. The rank-four near-group table attains the former. The rank-five
Izumi equivariantization attains the latter. Transfer of the simple classes
preserves both bounds over any algebraically closed field of
characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v w z

private theorem complex_bounds_of_rank_le_five {C : Type*} [Category* C] [FusionCategory ℂ C]
    (hr : Nat.card (SimpleClass C) ≤ 5) :
    (∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep ≤ 6) ∧
    fusionGlobalFPDim (C := C) ℂ ≤ 48 + 24 * Real.sqrt 3 := by
  rcases lt_or_eq_of_le hr with h|h
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with g|g
    · have e := fusionGlobalFPDim_le_of_rank_le_three (Nat.le_of_lt_succ g)
      refine ⟨?_,by linarith [Real.sqrt_nonneg 3]⟩
      intro i j l
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ g) with f|f
      · exact (fusionMultiplicity_le_one_of_rank_le_two (Nat.le_of_lt_succ f) i j l).trans
          (by decide)
      let := SimpleClass.fintype ℂ C
      rw [Nat.card_eq_fintype_card] at f
      exact (RankThree.fusionMultiplicity_le_two f i j l).trans (by decide)
    obtain ⟨mul,_,bound,_⟩ := RankFour.rank_four_sharp_bounds g
    exact ⟨mul,by linarith [Real.sqrt_nonneg 3]⟩
  obtain ⟨mul,_,bound,_⟩ := RankFive.rank_five_sharp_bounds h
  exact ⟨fun i j l => (mul i j l).trans (by decide), bound⟩

variable (k : Type z) [Field k] [IsAlgClosed k] [CharZero k]

/-- Sharp uniform bounds for all fusion categories of rank at most five. -/
theorem fusion_bounds_of_rank_le_five {C : Type u} [Category.{v} C] [FusionCategory k C]
    (hr : Nat.card (SimpleClass C) ≤ 5) :
    (∀ i j l : SimpleClass C, fusionMultiplicity k i.rep j.rep l.rep ≤ 6) ∧
    fusionGlobalFPDim (C := C) k ≤ 48 + 24 * Real.sqrt 3 := by
  obtain ⟨D,_,_,e,mul,_,dim,_⟩ := FusionCategory.exists_complex_simpleClasses k C
  obtain ⟨m,d⟩ := complex_bounds_of_rank_le_five ((Nat.card_congr e).symm.trans_le hr)
  exact ⟨fun i j l => (mul i j l).trans_le (m _ _ _),dim.trans_le d⟩

section Family
variable {I : Type w} (C : I → Type u) [∀ i, Category.{v} (C i)] [∀ i, FusionCategory k (C i)]

/-- Representatives can be chosen from the given family, even across ranks. -/
theorem finite_tensor_family_of_rank_le_five (h : ∀ i, Nat.card (SimpleClass (C i)) ≤ 5) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  finite_tensor_family_of_bounded_dimension k C fun i => (fusion_bounds_of_rank_le_five k (h i)).2

/-- Finiteness in the category and morphism universes of the family. -/
theorem finite_tensor_quotient_of_rank_le_five (h : ∀ i, Nat.card (SimpleClass (C i)) ≤ 5) :
    Finite (Quotient (tensorFamilySetoid k C)) :=
  (finite_quotient_iff_finite_representatives _).mpr
    (finite_tensor_family_of_rank_le_five k C h)

end Family

/-- All tensor classes of a fixed rank in this range form a finite set. -/
theorem FusionModel.finite_tensor_of_fixed_rank {n : ℕ} (hn : n ≤ 5) :
    Finite (Quotient (tensorRelation
      (fun X : FusionModel.{u,v,z} k => Nat.card (SimpleClass X.carrier) = n))) :=
  finite_tensor_quotient_of_rank_le_five k (fun P : {X : FusionModel.{u,v,z} k //
    Nat.card (SimpleClass X.carrier) = n} => P.val.carrier) (fun P => P.property.trans_le hn)

end CatLib
