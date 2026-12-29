/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:27:08 +08:00
-/
module

public import CatLib.Classification.Modular.BraidedAdmission
public import CatLib.Classification.Modular.LowRankCounts
public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Classification.RankFive.GradedSpherical

/-!
# Ribbon existence and nondegenerate braided classes in low rank

Up to rank four sphericality is unconditional, even before choosing
a braiding. In rank five every nondegenerate braiding admitting a
nontrivial proper fusion subcategory is covered, and the four listed
fusion rules are precisely the rules of categories admitting a ribbon.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionCenter FusionTable PrimeModularRule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {n : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

/-- No nondegeneracy is needed for ribbon existence through rank four. -/
theorem ribbon_through_four (lo : 2 ≤ n) (hi : n ≤ 4) (h : Nat.card (SimpleClass C) = n) :
    Nonempty (RibbonStructure C) := by
  by_cases four : n = 4
  · obtain ⟨p,hp⟩ := RankFour.spherical_of_rank_four (h.trans four)
    exact ⟨ribbonOfSphericalPivot ℂ p hp⟩
  let := BraidedFusionCategory.ofExisting ℂ C
  exact ModularRankModel.exists_ribbon_small lo (by omega) { carrier := C, rank := h }

/-- The numerical classification up to braided equivalence requires no ribbon input. -/
theorem nondegenerate_count_through_four (lo : 2 ≤ n) (hi : n ≤ 4) :
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,0} n) = (counts n).1 := by
  rw [← (ModularRankModel.card_braided_eq_iff n).mpr
    (fun P => ribbon_through_four lo hi P.val.rank)]
  exact congrArg Prod.fst (counts_universe.{u} n)

theorem nondegenerate_count_four :
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,0} 4) = 33 :=
  (nondegenerate_count_through_four (by decide : 2 ≤ 4) le_rfl).trans (congrArg Prod.fst counts_four)

/-- A nondegenerate braided category of rank five with a nontrivial proper fusion
subcategory carries a ribbon, irrespective of its multiplication table. -/
theorem ribbon_five_of_subcategory (nd : IsMugerNondegenerate C)
    (h : Nat.card (SimpleClass C) = 5) (S : ClosedSimpleClasses ℂ C)
    (nt : S ≠ ClosedSimpleClasses.trivial ℂ) (proper : S ≠ ⊤) :
    Nonempty (RibbonStructure C) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let := SimpleClass.fintype ℂ C
  obtain ⟨p,hp⟩ := RankFive.spherical_of_subcategory (Nat.card_eq_fintype_card.symm.trans h)
    nd S nt proper
  exact ⟨ribbonOfSphericalPivot ℂ p hp⟩

private theorem ribbon_five_realization (i : Fin 4)
    (P : BraidedRealization.Nondegenerate.{1,0} (five i).entry.laws) :
    Nonempty (RibbonStructure P.val.C) := by
  fin_cases i
  · exact LowRankPointed.Shape.nondegenerate_ribbon .cyclicFive P
  · exact SlTwo.LevelFour.nondegenerate_ribbon P
  · exact adjoint_ribbon adjointNine_even (by decide) (by decide) P.val
  · exact AdjointThreeFour.exists_ribbon P

/-- Transport existence from a numbered standard model to a category in any universes. -/
theorem ribbon_five_of_rule (nd : IsMugerNondegenerate C) (i : Fin 4)
    (h : Relabels (categoryRule ℂ C) (five i).entry.table) :
    Nonempty (RibbonStructure C) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨B,b,F,⟨E⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  let := SimpleClass.fintype ℂ B
  let := SimpleClass.fintype ℂ C
  have t := FusionRulesEquiv.nonempty_iff_relabels.mp ⟨FusionRulesEquiv.ofEquivalence ℂ E.equiv⟩
  obtain ⟨Q⟩ := (categorification_iff_relabels ℂ (five i).entry.laws).mpr (t.trans h)
  obtain ⟨r⟩ := ribbon_five_realization i ⟨{C := B, identification := Q},
    Frobenius.nondegenerate_pullback ℂ E.equiv nd⟩
  exact ⟨r.pullback E.symm.equiv.functor⟩

theorem ribbon_iff_listed (lo : 2 ≤ n) (hi : n ≤ 5) (nd : IsMugerNondegenerate C)
    (h : Nat.card (SimpleClass C) = n) :
    Nonempty (RibbonStructure C) ↔ ∃! i, Relabels (categoryRule ℂ C) (rows n i).table := by
  let := BraidedFusionCategory.ofExisting ℂ C
  constructor
  · rintro ⟨r⟩
    exact unique lo hi (r.isModular_of_isMugerNondegenerate ℂ nd) h
  · rintro ⟨i,hi',_⟩
    by_cases five : n = 5
    · clear h
      subst n
      exact ribbon_five_of_rule nd i hi'
    exact ribbon_through_four lo (by omega) h

theorem nondegenerate_count_five_lower :
    22 ≤ Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,0} 5) := by
  have eq : Nat.card (ModularRankModel.BraidedClasses.{u} 5) = 22 :=
    congrArg Prod.fst ((counts_universe.{u} 5).trans counts_five)
  exact eq ▸ ModularRankModel.card_braided_le.{u} 5

end CatLib.LowRankModular
