/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:20:40 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenModularity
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

theorem even_prime_of_prime_rank (odd : k % 2 = 1) (hp : Nat.Prime (k / 2 + 1)) :
    (evenRibbon k).IsPrimeModular ℂ :=
  RibbonStructure.isPrimeModular_of_prime_rank (even_modular odd) ((even_rank k).symm ▸ hp)

/-- At level seven every nonvacuum integral spin has another
nonvacuum constituent in its square. Thus no rank-two factor splits off. -/
theorem even_prime_seven : (evenRibbon 7).IsPrimeModular ℂ := by
  refine RibbonStructure.isPrimeModular_of_rank_four (even_modular (by decide)) (even_rank 7) ?_
  intro y hy _ closed
  obtain ⟨i,rfl⟩ := (evenLabels 7).surjective y
  rw [← evenLabels_zero] at hy closed
  have ne : i ≠ 0 := (evenLabels 7).injective.ne_iff.mp hy
  obtain ⟨j,hj,nz,n⟩ := (show ∀ i : Fin 4, i ≠ 0 → ∃ j, evenTable 7 i i j ≠ 0 ∧
    j ≠ 0 ∧ j ≠ i by decide +kernel) i ne
  have h : categoryTable ℂ (evenLabels 7) i i j ≠ 0 := by rwa [even_categoryTable]
  rcases closed _ h with e|e
  · exact (nz ((evenLabels 7).injective e)).elim
  · exact (n ((evenLabels 7).injective e)).elim

end CatLib.SlTwo.SU2
