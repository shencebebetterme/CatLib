/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:31:07 +08:00
-/
module

public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.Classification.RankThree.Consequences
public import CatLib.FusionCategory.Finiteness.ModularBound
public import CatLib.FusionCategory.Finiteness.ModularRank

/-! # Finiteness of fusion and modular categories through rank three

The rank-two classification gives `X² = 1` or `X² = 1 + X`. Therefore
all structure constants through rank two are at most one. Together with
the sharp dimension bound in rank three, this bounds `FPdim(C)` even for
nonintegral categories. The categorical finiteness theorem then gives
actual tensor representatives and finite quotients by ribbon equivalence.

See Ostrik, *Fusion categories of rank 2* and *Pivotal fusion categories
of rank 3*, the rank-three classification in CatLib, and Bruillard, Ng,
Rowell and Wang, *Rank-finiteness for modular categories*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u w v

section SmallRank
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- In ranks one and two every simple fusion channel has dimension at most one.
For three nonunit labels, this is the coefficient `Nˣₓₓ` of the rank-two rule. -/
theorem fusionMultiplicity_le_one_of_rank_le_two (hr : Nat.card (SimpleClass C) ≤ 2)
    (i j l : SimpleClass C) : fusionMultiplicity ℂ i.rep j.rep l.rep ≤ 1 := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [Nat.card_eq_fintype_card] at hr
  by_cases hi : i = fusionUnitClass ℂ
  · subst i
    have h := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℤ => M l j)
      (simpleFusionMatrix_unit (C := C) ℂ)
    change (fusionMultiplicity ℂ _ _ _ : ℤ) = (1 : Matrix _ _ ℤ) l j at h
    rw [Matrix.one_apply] at h
    split at h <;> omega
  by_cases hj : j = fusionUnitClass ℂ
  · subst j
    have h := simpleFusionMatrix_unitColumn ℂ i l
    change (fusionMultiplicity ℂ _ _ _ : ℤ) = _ at h
    split at h <;> omega
  by_cases hl : l = fusionUnitClass ℂ
  · subst l
    have h := fusionMultiplicity_unit ℂ i j
    split at h <;> omega
  have two : Fintype.card (SimpleClass C) = 2 :=
    le_antisymm hr (Fintype.one_lt_card_iff.mpr ⟨_, _, hi⟩)
  obtain ⟨P⟩ := RankTwo.nonempty_presentation ℂ C two
  rw [(P.labels i).resolve_left hi, (P.labels j).resolve_left hj, (P.labels l).resolve_left hl]
  exact P.nonunit_multiplicity.trans_le (P.coefficient_le_one two)

/-- The rank-three upper bound `6 + 2√3` holds uniformly through rank three.
In the two lower ranks the row-sum bound alone gives `FPdim(C) ≤ 8`. -/
theorem fusionGlobalFPDim_le_of_rank_le_three (hr : Nat.card (SimpleClass C) ≤ 3) :
    fusionGlobalFPDim (C := C) ℂ ≤ 6 + 2 * Real.sqrt 3 := by
  rcases lt_or_eq_of_le hr with h | h
  · have b : Nat.card (SimpleClass C) ≤ 2 := Nat.le_of_lt_succ h
    apply (fusionGlobalFPDim_le_of_rank_and_multiplicity ℂ b
      (fusionMultiplicity_le_one_of_rank_le_two b)).trans
    have hs : 1 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    norm_num
    linarith
  · let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
    let := Fintype.ofFinite (SimpleClass C)
    rw [Nat.card_eq_fintype_card] at h
    exact (RankThree.category_sharp_global_dimension h).1

end SmallRank

section Family
variable {I : Type w} (C : I → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, FusionCategory ℂ (C i)]

/-- For complex fusion categories of rank at most three, tensor representatives
can be chosen from the given family, even when the ranks differ. -/
theorem finite_tensor_family_of_rank_le_three (h : ∀ i, Nat.card (SimpleClass (C i)) ≤ 3) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal :=
  finite_tensor_family_of_bounded_dimension ℂ C fun i => fusionGlobalFPDim_le_of_rank_le_three (h i)

variable {C}

/-- Ribbon equivalence classes are finite through rank three, including
degenerate and nonintegral examples. -/
theorem finite_ribbon_quotient_of_rank_le_three [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i))
    (h : ∀ i, Nat.card (SimpleClass (C i)) ≤ 3) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) :=
  (finite_ribbon_quotient_iff_bounded_dimension ℂ r).mpr
    ⟨_, fun i => fusionGlobalFPDim_le_of_rank_le_three (h i)⟩

end Family

/-- Unconditional rank-finiteness for all complex modular categories
of rank `n ≤ 3`, up to linear ribbon equivalence ignoring the numbering. -/
theorem ModularRankModel.finite_of_rank_le_three {n : ℕ} (hn : n ≤ 3) :
    Finite (Quotient (ModularRankModel.ribbonSetoid.{u} n)) := by
  apply finite_ribbon_quotient_of_rank_le_three
    (C := fun X : ModularRankModel.{u} n => X.carrier) ModularRankModel.twist
  intro X
  simpa using (Nat.card_congr X.numbering.symm).trans_le (by simpa using hn)

end CatLib
