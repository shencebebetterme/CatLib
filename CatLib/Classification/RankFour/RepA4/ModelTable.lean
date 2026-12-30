/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:18:57 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Model
public import CatLib.Classification.RankFour.RepA4.Table
public import CatLib.FusionCategory.Pointed.Braided.EquivariantRibbon

/-! # The fusion rule and distinguished twist of both triality models -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open FusionCenter
variable (b : Bool)

/-- The nonidentity degrees form the orbit underlying the exceptional simple. -/
abbrev triplet : Model b := (triality b).induced Klein.x

instance : Simple (triplet b) :=
  (triality b).simple_induced Klein.x fun g => rotate_free g _ (by decide +kernel)

theorem model_table : ∃ e : Fin 4 ≃ SimpleClass (Model b),
    categoryTable ℂ e = RankFour.Model.repA4.table ∧ e 1 = SimpleClass.of (triplet b) := by
  refine exists_labels ?_ (triality b).model_integral (SimpleClass.of (triplet b)) ?_
  · rw [(triality b).model_dimension,card_three,
      show Nat.card Klein = 4 from Shape.kleinFour.card]
    norm_num
  · rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso _),(triality b).induced_dimension,card_three]
    norm_num

def labels := (model_table b).choose

theorem table : categoryTable ℂ (labels b) = RankFour.Model.repA4.table :=
  (model_table b).choose_spec.1

theorem triplet_twist : twistScalar ℂ (triality b).ribbon (labels b 1) = (BoolSign.sign b : ℂ) := by
  unfold labels
  rw [(model_table b).choose_spec.2]
  apply twistScalar_of_iso _ _ (SimpleClass.repOfIso (triplet b))
  rw [(triality b).induced_twist,diagonal,ite_eq_right (by decide +kernel : Klein.x ≠ 1)]
  rfl

end CatLib.RankFour.RepA4
