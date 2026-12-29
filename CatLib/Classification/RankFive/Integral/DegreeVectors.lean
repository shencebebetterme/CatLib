/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:26:31 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Rules
public import CatLib.Models.RankFive.Lpr24.Dimension

/-! # Positive characters of the nine integral rank-five rules

The two nonbraidable tables have the same degree vectors as the Klein
Tambara–Yamagami and symmetric-group tables respectively. Thus seven
distinct global dimensions occur among the nine rules.
-/

@[expose] public section
namespace CatLib.RankFive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace IntegralRule

/-- In the fixed numbering of the rank-five registry. -/
def degrees : IntegralRule → Fin 5 → ℕ
  | .vecC5 => ![1,1,1,1,1]
  | .tyKlein => ![1,1,1,1,2]
  | .repD14 => ![1,1,2,2,2]
  | .repAffine20 => ![1,1,1,1,4]
  | .repFrobenius21 => ![1,1,1,3,3]
  | .repS4 => Lpr24.dimension
  | .repA5 => ![1,3,3,4,5]

theorem dimension_character (r : IntegralRule) :
    r.table.DimensionCharacter (fun i => (r.degrees i : ℝ)) :=
  .of_nat (by cases r <;> decide +kernel)

theorem order_eq_sum (r : IntegralRule) : r.order = ∑ i, r.degrees i ^ 2 := by
  cases r <;> decide +kernel

/-- The global dimension of each table is the order of its group. -/
theorem global_dimension (r : IntegralRule) : r.table.globalFPDim = r.order :=
  r.dimension_character.global_eq_nat r.order_eq_sum.symm

theorem integral_dimensions (r : IntegralRule) :
    ∀ i, ∃ z : ℤ, r.table.fpDim i = z :=
  r.dimension_character.integral

end IntegralRule

theorem tyC4_character :
    (table .tyC4).DimensionCharacter (fun i => (IntegralRule.tyKlein.degrees i : ℝ)) :=
  .of_nat (by decide +kernel)

theorem integralTensor_character {m : Model} (mem : m ∈ integralTensorModels) :
    ∃ r : IntegralRule, (table m).DimensionCharacter (fun i => (r.degrees i : ℝ)) := by
  rcases (mem_integralTensorModels m).mp mem with ⟨r,rfl⟩|rfl|rfl
  · exact ⟨r,r.dimension_character⟩
  · exact ⟨.tyKlein,tyC4_character⟩
  · exact ⟨.repS4,Lpr24.table_character⟩

theorem integralTensor_dimensions {m : Model} (mem : m ∈ integralTensorModels) :
    ∀ i, ∃ z : ℤ, (table m).fpDim i = z := by
  obtain ⟨_,h⟩ := integralTensor_character mem
  exact h.integral

end CatLib.RankFive
