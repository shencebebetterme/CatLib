/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:04:16 +08:00
-/
module

public import CatLib.Models.RankFive.Verification

/-! # Integral rank-five rules with and without braidings -/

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

/-- The seven group representation tables. -/
def integralModels : Finset Model := Finset.univ.image IntegralRule.model

/-- The integral fusion rules, including the cyclic Tambara–Yamagami
rule and the non-self-dual table of order twenty-four. -/
def integralTensorModels : Finset Model := insert .tyC4 (insert .lpr24 integralModels)

theorem mem_integralTensorModels (m : Model) :
    m ∈ integralTensorModels ↔ (∃ r : IntegralRule, m = r.model) ∨ m = .tyC4 ∨ m = .lpr24 := by
  simp only [integralTensorModels, integralModels, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and]
  grind

theorem integralTensorModels_card : integralTensorModels.card = 9 := by decide +kernel

open FusionTable

/-- Uniqueness of a row applies also to coefficients on unlabeled simple objects. -/
theorem unique_model {I : Type*} {N : I → I → I → ℕ} {s : Finset Model}
    (h : ∃ m ∈ s, Relabels N (table m)) :
    ∃! m, m ∈ s ∧ Relabels N (table m) := by
  obtain ⟨m,mem,w⟩ := h
  exact ⟨m,⟨mem,w⟩,fun _ u => eq_of_isomorphic (u.2.symm.trans w)⟩

/-- Finite recognition by a list of models, with a unique matching entry when it succeeds. -/
theorem model_match_iff {s : Finset Model} {t : FusionTable 5} :
    (∃ m ∈ s, t.Isomorphic (table m)) ↔ ∃! m, m ∈ s ∧ t.Isomorphic (table m) :=
  ⟨fun h => unique_model (N := t) h,ExistsUnique.exists⟩

end CatLib.RankFive
