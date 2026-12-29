/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:04:16 +08:00
-/
module

public import CatLib.Models.RankFive.Verification

/-! # Integral rank-five rules admitting braidings -/

@[expose] public section
namespace CatLib.RankFive
set_option backward.isDefEq.respectTransparency false

/-- The integral part of the braided rank-five catalogue. -/
inductive IntegralRule where
  | vecC5
  | tyKlein
  | repD14
  | repAffine20
  | repFrobenius21
  | repS4
  | repA5
  deriving DecidableEq, Fintype, Repr

namespace IntegralRule

def model : IntegralRule → Model
  | .vecC5 => .vecC5
  | .tyKlein => .tyKlein
  | .repD14 => .repD14
  | .repAffine20 => .repAffine20
  | .repFrobenius21 => .repFrobenius21
  | .repS4 => .repS4
  | .repA5 => .repA5

abbrev table (r : IntegralRule) := RankFive.table r.model

theorem laws (r : IntegralRule) : r.table.Laws 0 (dual r.model) := table_laws r.model

def order : IntegralRule → ℕ
  | .vecC5 => 5
  | .tyKlein => 8
  | .repD14 => 14
  | .repAffine20 => 20
  | .repFrobenius21 => 21
  | .repS4 => 24
  | .repA5 => 60

theorem separated : Function.Injective model := by unfold Function.Injective; decide +kernel
theorem order_injective : Function.Injective order := by unfold Function.Injective; decide +kernel

theorem eq_of_relabels {r s : IntegralRule} (h : FusionTable.Relabels r.table s.table) :
    r = s := separated (eq_of_isomorphic h)

theorem card : Fintype.card IntegralRule = 7 := by decide

end IntegralRule
end CatLib.RankFive
