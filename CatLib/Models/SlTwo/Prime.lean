/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:20:40 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenModularity
public import CatLib.Models.SlTwo.EvenRule
public import CatLib.Classification.Modular.ModelRules
public import CatLib.Classification.RankFour.Modular.Primality
public import CatLib.FusionCategory.Pointed.Rank

@[expose] public section

/-! # Prime SU(2) models and their integral sectors -/

noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory Transitive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable (k : ℕ)

theorem prime_of_succ_prime (hp : Nat.Prime (k+1)) :
    (RibbonCategory.ribbon (C := SU2 k)).IsPrimeModular ℂ :=
  RibbonStructure.isPrimeModular_of_prime_rank (modular k).modular ((rank k).symm ▸ hp)

theorem level_one_pointed : IsPointedTensorCategory (C := SU2 1) := by
  let := SimpleClass.fintype ℂ (SU2 1)
  rw [pointed_iff_globalFPDim_eq_rank ℂ, ← Nat.card_eq_fintype_card, rank, globalFPDim]
  norm_num [Real.sin_pi_div_three, div_pow, Real.sq_sqrt]

theorem fusion_rule : FusionTable.Relabels (table k) (categoryRule ℂ (SU2 k)) := by
  rw [← (data k).categoryTable_eq]
  exact categoryTable_relabels ℂ _

local instance : BraidedFusionCategory ℂ (EvenPart k) :=
  BraidedFusionCategory.ofExisting ℂ (EvenPart k)

theorem even_rank : Nat.card (SimpleClass (EvenPart k)) = k / 2 + 1 :=
  (Nat.card_congr (evenLabels k).symm).trans (Nat.card_fin _)

theorem integral_rule (m : ℕ) : FusionTable.Relabels (ModularData.psu2Rule m)
    (categoryRule ℂ (EvenPart (2*m+1))) := by
  refine (FusionTable.relabels_reindex _ (ModularData.evenLabels m)).trans ?_
  rw [← even_categoryTable]
  exact categoryTable_relabels ℂ _

/-- All odd-level even sectors are prime, without restrictions on rank. -/
theorem even_prime_of_odd (odd : k % 2 = 1) : (evenRibbon k).IsPrimeModular ℂ :=
  ⟨even_modular odd,fun S _ => even_closed odd (evenLabels k) (even_categoryTable k) S⟩

set_option linter.unusedVariables false in
theorem even_prime_of_prime_rank (odd : k % 2 = 1) (hp : Nat.Prime (k / 2 + 1)) :
    (evenRibbon k).IsPrimeModular ℂ :=
  even_prime_of_odd k odd

theorem even_prime_seven : (evenRibbon 7).IsPrimeModular ℂ :=
  even_prime_of_odd 7 (by decide)

end CatLib.SlTwo.SU2
